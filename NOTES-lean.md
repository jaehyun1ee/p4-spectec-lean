# P4-SpecTec → Lean 생성기 (2차) 작업 노트

> **용어.** 이 문서는 용어를 영어로 쓴다. relation: 스펙의 `relation` 이 옮겨진 Lean 의 `inductive … : Prop`. premise: rule 의 가로줄 위 조건. constructor: `inductive` 의 각 경우. induction: 유한한 evidence 를 따라 내려가는 증명. coinduction: 끝없이 이어질 수 있는 것에 대해 "매 단계가 괜찮다"를 보이는 증명. predicate: 값을 받아 명제를 내는 것. tree: 실행을 나타내는 itree. stuck: 실행이 더 갈 수 없는데 값으로 끝난 것도 아닌 상태. fallback: 앞 rule 이 실패하면 다음 rule 을 시도하는 것 (`<|>`). negative premise: "성립하지 않는다"를 요구하는 premise. lemma: 다른 증명에 쓰려고 따로 증명해 둔 사실. axiom: 증명 없이 받아들인 명제.

브랜치 `leangen` (기준 `leanprep`, `36385d651`). 워크트리 `/root/leangen-retry/leangen`.
모든 수치는 이 서버(32코어, 메모리 121GB)에서 2026-12-27 ~ 28 에 실제로 돌려 얻은 값이다.
돌리지 않은 것은 9절에 따로 적었다.

## 0. 한눈에

| 단계 | 결과 |
|---|---|
| 1. AST + 출력기 + 예제 타입 | 됨. `p4spectec lean` 명령 |
| 2. 예제 relation | 됨. `lake build` 성공, `sorry` 0, 예제 정리 9개 |
| 3. 전체 스펙 타입 + relation | 됨. relation 쪽 선언 1,285개 중 placeholder 1개 (`unclassified`), Lean 오류 0 |
| 4. 예제 ITree 세 층 | 됨. SL 인터프리터와 15개 입력에서 같은 결과, 1개는 알려진 차이 |
| 5. 전체 스펙 ITree | 됨. 본문 1,040개 전부 생성·컴파일, placeholder 0. CRIS `itreeS` 에 연결됨 (4절 끝). host 가 필요 없는 요청 5개만 실행해 봤다 |
| 첫 증명 (예제) | 됨. 예제의 정의 4개에 대해 "relation 이 성립하면 실행 tree 가 그 결과로 끝난다" 를 증명. `sorry` 0. 전체 스펙에 대한 증명은 없다 (4절 끝) |
| loop 가 있는 예제 언어의 soundness | 됨 (예제만). 타입 검사를 통과한 문장의 실행 tree 는 끝나든 끝나지 않든 실패하지 않는다. coinduction 으로 증명, `sorry` 없음 (4절 끝) |
| 전체 스펙에서의 증명 | 진행 중. 주 정리 `main_soundness` 는 서술만 있고 증명은 `sorry`. 실행 정의 1,040개 중 303개는 "어떤 입력에도, host 가 무엇을 답하든 실패로 끝나지 않는다" 를 증명. 값 연산 17개 (`ValOps` 의 unary 5개, binary 12개) 는 "kind 가 맞는 입력이면 실패하지 않고 같은 kind 의 값을 낸다" 는 계약을 손으로 써서 증명. soundness 주 정리는 아직 없다 (4절 끝) |

브랜치 `leangen` 은 `github.com/jaehyun1ee/p4-spectec-lean` 에 올린다. `kaist-plrg/p4-spectec` 에 올렸던 `leangen` 은 지웠다 (2026-12-29).

전체(타입 + relation + ITree) 를 처음부터 빌드: 벽시계 1분 26초, 최대 메모리 3.53GB, `lake` 작업 352개, 오류 0, `sorry` 0.

## 1. 구현 위치와 실행 방법

| 무엇 | 어디 |
|---|---|
| 생성기 | `p4spectec/core/src/pass/leangen/` (7,591줄) |
| 진입 함수 | `pass::lean_with_warnings` (elab → algo → `leanprep::analyze` → `leanprep::apply(_, 3)` → `structure::convert`) → `leangen::generate` |
| CLI | `p4spectec/cli/src/lib.rs` 의 `lean` 명령 |
| 손으로 쓴 Lean | `p4spectec/lean/SpecTec/{Prelude,Builtin,Exec}.lean` (24 + 59 + 78줄). 생성할 때 출력 폴더로 복사된다 |
| 예시 | `examples/lean/mini/` (생성 결과 + `MiniExamples.lean` + `MiniRun.lean` + `check.sh`) |

생성기 안의 파일:

| 파일 | 역할 |
|---|---|
| `ast.rs` | Lean 문법 트리 (2절) |
| `print.rs` | 트리 → 텍스트. 이름을 문자열로 바꾸는 유일한 곳 |
| `name.rs`, `table.rs` | 이름 짓기, 정의마다의 Lean 이름과 모양 |
| `typ.rs`, `typdef.rs` | 타입 번역, 타입 선언 |
| `order.rs`, `layout.rs` | SCC 순서, 블록을 파일에 배치 |
| `support.rs` | 손으로 쓴 Lean 파일의 이름들 |
| `prop/` | relation 쪽: `def.rs` 선언, `exp.rs` 식·premise, `inline.rs` 바인딩을 패턴으로 되돌리기 |
| `exec/` | ITree 쪽: `mod.rs` 요청·본문·tie, `instr.rs` SL 명령, `exp.rs` 식·패턴 |

```bash
make build
# 생성: DIR 에 lake 프로젝트를 쓴다 (Spec/…, SpecTec/…, lakefile.toml, lean-toolchain)
bin/p4spectec lean spec -o DIR                                   # 전체 스펙
bin/p4spectec lean scripts/leanprep-mini.spectec -o DIR --root Mini
#   --no-prop / --no-itree   한쪽만 생성
#   --stats                  생성기가 센 수를 stderr 로
#   --axiomatize FILE        줄마다 적힌 Lean 이름을 axiom 으로 선언
#   --keep-bindings          바인딩 premise 를 AL 그대로 등식 hypothesis 로 둔다

# 컴파일 (elan 이 PATH 에 있어야 한다)
export PATH=$HOME/.elan/bin:$PATH
cd DIR && lake build

# 예제 전체 확인: SL 인터프리터 16개 입력 + lake build + 예제 정리 + #guard
./examples/lean/mini/check.sh
```

생성 폴더에는 `<Root>.decls.tsv` (선언마다 Lean 이름, 종류, 스펙 이름, 파일, 형태, 실패 이유) 와
`<Root>.fallbacks.tsv` (5절 항목 11) 가 함께 나온다.

`algo` 와 다른 명령의 동작은 바뀌지 않는다. pass 는 고치지 않았다 (`leanprep/mod.rs` 에서 `mod util` 을 `pub(crate)` 로 연 것이 전부).

## 2. Lean AST 모양과 이유

`ast.rs` 는 생성기가 실제로 내는 만큼만 가진 작은 트리다.

```text
File   { module, imports(계산됨), decls }
Decl   = Inductive | Structure | Def | Constant(axiom/opaque) | Instance | Mutual(Vec<Decl>) | …
Name   { module: ModPath, kind: NameKind, path: Vec<Seg> }   Seg { text, index }
Term   = Name | App | Lam | Arrow | Forall | Exists | And | Or | Not | Eq | Op
       | Match | If | Do(Vec<Stmt>) | OrElse | Matches | Tuple | List | Lit | Sort | Wild | …
Stmt   = Bind(pat, term) | BindOr(pat, term, alt) | Let | LetOr | Expr
```

- **이름은 구조로 든다.** `Seg.text` 는 스펙 글자 그대로이고 (`not-equal`, `end`), Lean 식별자로 바꾸는 일은 `print::ident` 한 곳에서만 한다. 그래서 이름 규칙이 하나이고 (5절 항목 12), 번역기는 문자열을 이어 붙이지 않는다.
- **`Raw(String)` 같은 구멍이 없다.** 번역할 수 없는 구성요소는 `Err(이유)` 가 되어 그 정의가 placeholder 로 기록된다.
- **import 는 계산한다.** 선언 안의 모든 `Name.module` 을 모아 파일 머리의 `import` 를 만든다. `layout` 이 이름마다 파일을 정한 뒤에 채워진다.
- **출력기는 얇다.** 괄호(우선순위)와 줄바꿈만 정한다. 뜻을 바꾸는 변환은 번역기(`prop/`, `exec/`) 에 있다.
- 손으로 쓴 Lean 은 고정 `.lean` 파일로 두었다. 생성기가 아는 것은 그 안의 이름뿐이다 (`support.rs`).

`prop/inline.rs` (바인딩 premise 를 패턴으로 되돌리기) 는 AL → AL 변환이지만 leanprep pass 로 두지 않았다. 결과가 실행되지 않고 논리로만 읽히는 변환이어서 인터프리터가 돌릴 수 없기 때문이다 (인터프리터는 이 premise 로 입력을 묶는다). 그래서 `NOTES.md` 의 pass 재검증 대상이 아니다.

## 3. 생성 파일 배치

```text
DIR/
  lakefile.toml, lean-toolchain (v4.36.0), Spec.lean (모든 파일을 import)
  SpecTec/Prelude.lean, Builtin.lean, Exec.lean      손으로 쓴 것
  Spec/Typ/<모듈>.lean                               타입: 스펙 모듈마다 한 파일
  Spec/Host/<스펙 파일>.lean                         builtin, extern 선언
  Spec/Rel/<스펙 폴더>/<스펙 파일>.lean               relation: 스펙 파일마다
  Spec/Rel/<스펙 폴더>/<스펙 파일>_<대표 이름>.lean   서로 부르는 relation 묶음 하나 = 한 파일
  Spec/Exec/Sig.lean                                 ITree 시그니처 (요청 타입)
  Spec/Exec/Body/<스펙 폴더>/<스펙 파일>.lean         ITree 본문: 스펙 파일마다. 서로 import 하지 않는다
  Spec/Exec/Tie.lean                                 ITree tie (요청 → 본문)
```

전체 스펙의 `Spec/` 아래 파일: **171개**, 4,423,050 바이트. 생성은 결정적이다 (네 번 생성해 모두 같음을 확인).

| 층 | 파일 수 | 바이트 | 파일별 컴파일 시간 (초): 최소 / 중앙 / p90 / 최대 / 합 |
|---|---|---|---|
| `Typ` | 17 | 120,165 | 0.13 / 0.17 / 11.12 / 36.22 / 50.6 |
| `Host` | 9 | 6,674 | 0.12 / 0.14 / 0.17 / 0.17 / 1.3 |
| `Rel` | 88 | 2,299,425 | 0.14 / 0.21 / 1.44 / 12.42 / 55.1 |
| `Exec` | 57 (Sig 1, Body 55, Tie 1) | 1,996,786 | 0.15 / 0.23 / 0.90 / 15.91 / 38.7 |
| 전체 | 171 | 4,423,050 | 0.13 / 0.21 / 0.84 / 39.82 / 157.3 |

파일 크기: 최소 307, 중앙 9,746, p90 65,556, 최대 296,135 바이트.
시간은 빌드가 끝난 프로젝트에서 파일 하나씩 `lake env lean <파일>` 을 8개 병렬로 돌려 잰 것이다 (층별 줄과 전체 줄은 서로 다른 실행이라 값이 조금 다르다). 이 측정 뒤에 파일 머리 주석의 문구 두 줄을 고쳤다. Lean 선언은 같고 바이트 수만 파일마다 수십 바이트 다르다.

가장 느린 파일 10개 (전체 실행 기준):

| 초 | 최대 메모리 | 바이트 | 파일 |
|---|---|---|---|
| 39.82 | 3.38GB | 39,947 | `Spec/Typ/IR.lean` |
| 17.05 | 1.86GB | 120,915 | `Spec/Exec/Sig.lean` |
| 14.43 | 0.95GB | 92,344 | `Spec/Rel/x05_valops/x2_operations_ValOps_cast_op.lean` |
| 13.62 | 1.58GB | 41,527 | `Spec/Typ/P4.lean` |
| 8.57 | 0.94GB | 234,548 | `Spec/Rel/x14_typing/x01_relation_Typing_Type_.lean` |
| 6.46 | 0.75GB | 60,542 | `Spec/Rel/x04_typops/x7_subst_TypOps_subst_typeIR.lean` |
| 2.98 | 0.68GB | 34,527 | `Spec/Rel/x04_typops/x6_free_TypOps_free_typeIR.lean` |
| 2.36 | 0.73GB | 287,939 | `Spec/Exec/Body/x21_eval/x01_relation.lean` |
| 2.20 | 0.73GB | 239,570 | `Spec/Exec/Body/x05_valops/x2_operations.lean` |
| 2.08 | 0.66GB | 43,470 | `Spec/Rel/x11_wf/x1_wellformed_Wf_Type_.lean` |

느린 것은 큰 파일이 아니라 큰 `mutual` 블록이다. `Typ/IR.lean` 은 40KB 인데 가장 느리고, 본문 파일은 288KB 여도 2초대다.
`Typ/IR.lean` 과 `Typ/P4.lean` 이 느린 것의 대부분은 `deriving BEq` 때문이다 (4절 단계 3).

파일 이름의 `x14_` 같은 `x` 는 Lean 모듈 이름이 숫자로 시작할 수 없어서 붙는다 (이름 규칙과 같은 규칙).

## 4. 단계별 결과

### 단계 1 — AST, 출력기, 예제 타입 : 됨

`scripts/leanprep-mini.spectec` 의 타입 4개가 `Mini/Typ/Test.lean` 로 나오고 컴파일된다. `p4spectec lean` 명령을 추가했다.

### 단계 2 — 예제 relation : 됨

- `examples/lean/mini` : `lake build` 성공 (ITree 포함 30 작업), `sorry` 0, `axiom` 0.
- `$is_numeric` 은 `Prior` 형태 (`is_numericPrior`, `¬ is_numericPrior b`), `Cast_neq` 는 `Success` 형태 (`Cast_neqOk`, `¬ ∃ r', Cast_neqOk a b r'`) 로 나온다.
- `MiniExamples.lean` 의 정리 9개가 컴파일된다. 요구된 셋이 들어 있다:
  `Cast (TUPLE [BOOL]) (TUPLE [INT])` 는 `OK`, `Cast (TUPLE [INT]) BOOL` 은 `FAIL`, `$is_numeric BOOL` 은 `false`.

### 단계 3 — 전체 스펙 타입 + relation : 됨

생성 (`--no-itree`): 1.06초, 최대 메모리 194MB. relation 쪽만의 파일은 `Spec/` 아래 114개다.

선언 (`Spec.decls.tsv`):

| 종류 | 형태 | 수 |
|---|---|---|
| syntax | `inductive` 495, `structure` 14, `abbrev` 101, `opaque` 2 | 612 |
| function (`dec`/`def`) | `inductive` 989, placeholder(`axiom`) 1 | 990 |
| relation | `inductive` | 205 |
| otherwise 보조 | `XPrior` 55, `XOk` 35 | 90 |
| builtin | `def` 12, `opaque` 30, `axiom` 7 | 49 |
| extern (함수·relation) | `opaque` 3, `axiom` 2 | 5 |

- **placeholder 1개**: `Anno#find_name_annotation_opt`. `Analysis.unclassified` 에 든 그 하나이고, 같은 타입의 `axiom` 으로 선언된다.
- **`axiom` 은 모두 10줄** (builtin 7, extern 2, placeholder 1), `opaque` 는 37줄 (타입 2, builtin 30, extern 3, 그리고 extern 타입의 `beq` 2). `sorry` 0.
- 생성기가 센 수: 부정된 relation premise (`¬ R …`) 5, 조건을 `Bool` 값으로 쓴 곳 117, recursion 쪽 premise 를 뺀 `Prior` 21 (5절 항목 8).

가장 큰 묶음 `Typing#Expr` 이 든 파일 (`x01_relation_Typing_Type_.lean`, relation 20개가 한 `mutual`, 234,548 바이트) 을 먼저 빌드했다:

| 무엇 | 벽시계 | 최대 메모리 |
|---|---|---|
| 이 파일과 그것이 import 하는 것만 (빈 상태에서, 작업 161개) | 79.0초 | 3.54GB |
| relation 쪽 전체를 빈 상태에서 (`--no-itree`, 작업 236개) | 82.2초 | 3.54GB |

두 값이 비슷한 것은 시간 대부분이 타입 파일(`Typ/IR.lean`) 을 기다리는 데 쓰이기 때문이다. `deriving BEq` 를 넣기 전(ITree 쪽을 만들기 전) 의 같은 측정은 26.5초 / 1.31GB, 전체 41.6초 / 1.31GB 였다. `BEq` 는 ITree 본문이 값을 비교하려고 필요한데, 타입 파일의 컴파일 시간을 크게 늘린다 (`Typ/IR.lean` 9.3초 → 40초). `--no-itree` 일 때도 `BEq` 를 낸다.

### 단계 4 — 예제 ITree 세 층 : 됨

`Mini/Exec/Sig.lean` (요청), `Mini/Exec/Body/leanprep_mini.lean` (본문 8개), `Mini/Exec/Tie.lean` 이 나오고 컴파일된다.

SL 인터프리터와 비교한 방법: `MiniCheck.spectec` 에 입력마다 `relation Check_<이름>` 을 두고 `p4spectec run --rel Test#Check_<이름>` 으로 돌린다. 같은 입력을 `MiniRun.lean` 의 `#guard` 가 생성된 트리로 돌린다 (연료 100 의 실행기 `SpecTec.run`). `check.sh` 가 둘을 모두 돌린다.

| 입력 | 인터프리터 | Lean |
|---|---|---|
| `$width` 3개, `$is_numeric` 2개, `Cast` 6개, `Cast_neq` 1개, `Type_eq` 3개 (모두 15개) | passed | 같은 값 |
| `$width(TUPLE [])` | 오류 (builtin `max_nat` 이 빈 리스트를 거부) | `0` |

- 마지막 줄이 알려진 차이다. Lean 함수는 전함수여서 `max_nat []` 에 값(0) 을 주었다 (`SpecTec/Builtin.lean` 에 함수마다 적혀 있다).
- `#guard` 는 22개다. 위 16개 외에 연료가 모자라면 바깥 `none` 이 되는 것, 최상위 진입점 `enter` 가 실패를 `stuck` 으로 바꾸는 것을 확인한다.
- `#guard` 의 기대값을 일부러 틀리게 바꾸면 빌드가 실패하는 것을 확인했다 (검사가 실제로 값을 본다).

### 단계 5 — 전체 스펙 ITree : 생성·컴파일 됨, 실행은 안 함

생성 (전체): 1.17초, 최대 메모리 220MB.

| 무엇 | 수 |
|---|---|
| 본문 (`def`) | 1,040 (함수 860, relation 180). placeholder 0 |
| 요청 (`Exec.Req_*` 의 constructor) | 1,052 = 본문 1,040 + extern 5 + builtin 7 |
| 요청 묶음 (`Exec.Req_<모듈>` 타입) | 27, 그 위에 `Exec.Req` |
| 본문 파일 | 55 |

SL 명령 수 (본문 전체): `let` 6,693, `if` 2,170, `return` 2,028, `case` 977, `result` 701, relation 호출 513, `if … holds` 46.
생성된 본문에서 센 수 (파일 머리의 주석 제외): `call (…)` 2,978, `SpecTec.check` 2,369, `<|>` 225, `List.mapM` 133, `SpecTec.attempt` 46, `SpecTec.ofOption` 21.

전체 빌드 (빈 상태에서, 타입 + relation + ITree): **벽시계 1분 25.9초, CPU 사용자 시간 208.0초, 최대 메모리 3.53GB, 작업 352개, 오류 0**.
이미 타입·relation 이 빌드된 상태에서 ITree 층만 다시 빌드하면 25.1초 / 1.85GB 다.

여기까지 오는 동안 Lean 이 거부한 것과 고친 것 (모두 생성기를 고쳤고, 정의 이름으로 갈라 처리한 것은 없다):

| Lean 오류 | 원인 | 고친 방법 |
|---|---|---|
| `tag for constructor … is too big` (1건 + 뒤따르는 97건) | 요청 타입 하나에 constructor 1,045개. Lean 런타임이 못 다룬다 | 요청을 스펙 모듈별 묶음(최대 128개) 으로 나누고 `Exec.Req` 는 묶음마다 constructor 하나 |
| `Unknown identifier` 607건, `invalid binder name` 12건 | `let C a b := e` 를 Lean 이 함수 `C` 의 정의로 읽는다 | 패턴을 괄호로: `let (C a b) := e` |
| `Application type mismatch` 6건 등 | 본문 이름 `Exec.IR.f` 안에서 `IR.id` 같은 이름이 `Exec.IR.…` 로 먼저 풀린다 | 본문 이름을 `Exec.IR_f` 로 (네임스페이스를 만들지 않는다) |
| `not supported by code generator` 15건 | `axiom` 으로 선언된 builtin 7개를 본문이 계산에 쓴다 | 그 builtin 들을 extern 처럼 host 에게 묻는 요청으로 |
| 생성기 쪽: "반복 패턴에의 바인딩" 79건 | `(pat)*` 에 묶는 `let` | 원소마다 패턴을 풀어 다시 모은다 (`List.map`/`List.mapM`) |

### 단계 5 뒤 — CRIS `itreeS` 연결 : 예제와 전체 스펙 모두 됨

CRIS-lean 원본은 건드리지 않았다. `itreeS` 와 `Paco` 디렉터리만 `/root/leangen-retry/cris-try/` 로 복사하고 (`.lake`, `.git` 제외), 거기서 `lake exe cache get` 으로 Mathlib (`v4.36.0`, 빌드된 파일 9,117개) 을 받았다. `MATHLIB_CACHE_DIR` 을 그 디렉터리 안으로 잡았다. 복사본은 7.8GB 이고 저장소 밖에 있다. `itreeS` 빌드: 작업 1,611개, 12.1초 (Mathlib 은 받은 것을 그대로 쓴다). Iris 와 CRIS 본체는 쓰지 않았다. 연결에 필요한 것은 `itreeS` 의 `itree`, `ITree.trigger`, `ITree.iter`, `sum1` 뿐이다.

**생성기를 한 곳 고쳐야 했다.** 본문의 모나드가 `{m : Type → Type}` 이었는데, `itree E R` 은 답 타입이 `Type` 이면 `Type 1` 에 산다 (`itree E R : Type (max (e + 1) ev r)`). 그래서 `m := itree …` 가 들어가지 않았다. 모나드를 `{m : Type → Type _}` 로 바꿨다 (`exec/mod.rs` 의 `binders_monad`, AST 에 `Sort::TypeAny`, `SpecTec/Exec.lean` 의 `check`/`ofOption`/`attempt`/`Handler`). Lean 이 `_` 를 정의마다 우주 매개변수로 만든다. `Option` 실행기는 그대로 동작한다 (예제 `check.sh` 다시 통과, 전체 스펙 다시 빌드 1분 25.9초 / 3.54GB / 오류 0).

연결 파일은 손으로 쓴 `examples/lean/mini/cris/MiniTree.lean` (75줄) 이다:

| 정의 | 뜻 |
|---|---|
| `CallE`, `HostE` | 이벤트 두 종류. `call req : CallE (Option A)`, `host req : HostE (Option A)`. 답의 `none` 이 실패다 |
| `body req : itree (CallE +' HostE) (Option A)` | `Exec.handle` 을 `m := itree (CallE +' HostE)` 로 한 번 인스턴스화. 본문 하나가 트리이고, 안쪽 요청은 아직 답하지 않은 이벤트다 |
| `unfold answer : itree (CallE +' HostE) R → itree HostE R` | `call` 이벤트마다 그 본문을 이어 붙인다 (`ITree.iter`). 펼칠 때마다 `Tau` 하나. 연료가 없다 |
| `tree req : itree HostE (Option A)` | 닫힌 트리. host 이벤트만 남는다 |
| `walk host steps tr` | 확인용. 트리를 최대 `steps` 걸음 따라간다 |

`itreeS` 에는 상호 recursion 을 닫는 연산 (`mrec`) 이 없어서 `unfold` 를 `ITree.iter` 로 직접 썼다. 이 파일의 이벤트 모양은 내가 정한 것이고 CRIS 본체의 모양과 다르다. CRIS 모양으로 맞춘 것은 바로 아래 절이다.

확인한 것:

- 예제: `MiniTreeRun.lean` 의 `#guard` 19개 통과 (`examples/lean/mini/cris/check.sh /root/leangen-retry/cris-try`). 그중 16개는 단계 4 의 16개 입력과 같은 기대값이다. 즉 SL 인터프리터 = 연료 실행기 = `itreeS` 트리 (알려진 차이 1개 포함). 기대값을 일부러 틀리게 하면 실패하는 것도 확인했다.
- 전체 스펙: 같은 파일에서 이름만 바꾼 `SpecTree.lean` 이 전체 스펙의 `Exec.handle` 로 컴파일된다. 그 파일 하나 6.6초, 최대 메모리 2.79GB, 오류 0. 저장소에는 넣지 않았다 (전체 스펙 출력을 커밋하지 않으므로).
- 전체 스펙 트리 실행: host 가 필요 없는 `Stdlib` 요청 5개를 `walk` 로 따라갔다. `init_ 4` → `[3, 2, 1, 0]`, `exists_ [false, true]` → `true`, `forall_ [false, true]` → `false`, `repeat_ 7 3` → `[7, 7, 7]`, `filter_ [1, 2, 3] [true, false, true]` → `[1, 3]`. 스펙의 정의를 눈으로 읽은 것과 같다. 인터프리터로 같은 입력을 돌려 비교하지는 않았다.
- `#print axioms MiniTree.tree`: `propext`, `Classical.choice`, `Quot.sound` (Mathlib 의 `PFunctor.M` 에서 온다).

### CRIS 본체의 모양에 맞추기 : 예제와 전체 스펙 모두 됨

CRIS 본체 (`CRIS/Common/Events.lean`, `CRIS/Modules/LMod.lean`, `LModTr.lean`, `CRIS/Lib/Any.lean`, `ITreelib.lean`) 와 기존 P4 포팅 (`/root/dev-soundness/p4-soundness/Soundness/P4` 의 `StaticSourceEvaluationRuntime.lean`, `StaticSourceEvaluationDirectMachine.lean`, `ProgramRefinement/Model.lean`) 을 읽었다. 둘 다 읽기만 했다. `Iris` 와 `CRIS` 디렉터리도 `/root/leangen-retry/cris-try/` 로 복사해 `CRIS.Modules.SMod`, `CRIS.Modules.Mod`, `CRIS.Lib.ITreelib` 까지 빌드했다 (작업 3,052개, 벽시계 1분 9초). CRIS 의 시뮬레이션 증명 (`Simulations/`, `Cancellation/`) 과 예제는 빌드하지 않았다.

읽어서 알게 된 것:

| 무엇 | CRIS / 기존 포팅 | `MiniTree.lean` (내가 정한 것) | 맞추려면 |
|---|---|---|---|
| 이벤트의 우주 | `Type (g+1) → Type (g+2)` | `Type → Type 1` | 답을 `ULift` 로 올린다 |
| 실패 | 답이 없다. `triggerUB` / `triggerNB` (`coreE` 의 `Take False` / `Choose False`) 로 멈춘 트리이고, 기존 포팅은 모드 비트 `ub` 로 고른다 | 답 `Option A` 의 `none` | 본문이 도는 동안은 `Option` 으로 두고 맨 끝에서 `unwrapU` / `unwrapN` |
| 스펙 정의 사이의 호출 | CRIS 의 `callE.Call (fn : String) (args : Any.t)` 이 **아니다**. 기존 포팅은 타입이 있는 요청 (`Program.request tag input`) 을 모듈 안에서 닫는다 | 타입이 있는 요청 `CallE.call req` | 그대로 |
| recursion 을 닫는 법 | 기존 포팅의 `Program.run`: 요청을 만나면 그 본문을 이어 붙이고 `CRIS.iterC` 로 돈다 | `ITree.iter` 로 같은 일 | `ITree.iter` → `CRIS.iterC` (맨 앞에 `Tau` 하나 더) |
| CRIS 모듈 | 함수는 `Any.t → itree _ Any.t`. 기존 포팅은 `entry` 하나만 내보낸다 | 없음 | `LMod` 에 `entry` 하나 |

즉 **recursion 을 닫는 법은 기존 포팅과 같은 방식**이다 (이름만 `iter` 와 `iterC` 로 달랐다). 생성된 본문이 `[Monad m]` 과 `call` 에만 기대는 것도 기존 포팅의 `Program` (ret / lift / request 의 자유 모나드) 과 같은 역할이다.

**다른 점은 실패다.** 기존 포팅에서 실패는 되돌릴 수 없는 UB/NB 이고, 겹치는 규칙은 `coreE.Choose` 로 고른다. 생성된 본문은 `OptionT` 라서 실패한 뒤 다음 규칙으로 넘어간다 (`<|>` 225곳, 그중 요청 뒤가 136곳). 그래서 실패를 본문 안에서 바로 UB/NB 로 바꿀 수 없고, 닫힌 트리의 맨 끝에서만 바꿨다. 이 차이가 CRIS 의 시뮬레이션 증명을 쓸 때 어떤 부담이 되는지는 증명을 해 보지 않아 **모른다**.

손으로 쓴 `examples/lean/mini/cris/MiniCris.lean` (89줄) 이 위 "맞추려면" 열을 그대로 한 것이다: `CallE : CRIS.iEvent`, `body`, `close` (`CRIS.iterC`), `tree ub host req : itree E A` (`[coreE -< E]`), `lmod ub req : CRIS.LMod.t PUnit`, `compiled ub req := CRIS.LMod.compile (lmod ub req)`. 생성기는 더 고치지 않았다.

확인한 것:

- 예제: `MiniCris` 가 컴파일된다 (`LMod.compile` 까지). `MiniCrisRun.lean` 의 `#guard` 18개 통과. 16개 입력이 `coreE` 만 있는 트리에서 같은 값을 내고, 실패하는 2개 입력은 이벤트 (멈춤) 에 닿는다. `check.sh` 가 이것까지 돌린다.
- 전체 스펙: 이름만 바꾼 `SpecCris.lean` 이 컴파일된다. 그 파일 6.0초, 최대 메모리 2.98GB, 오류 0. `init_ 4` 와 `filter_` 두 요청을 따라가 같은 값을 얻었다.
- 확인하지 않은 것: `LMod.compile` 로 나온 트리는 따라가 보지 않았다 (타입만 맞췄다). `SMod` / `Mod` 와 `fnsem` 마스크, `crisE` 위의 `wsim` 은 쓰지 않았다. host 는 아무것도 답하지 않는 것만 넣어 봤다.

### 첫 증명 — 예제에서 relation 과 실행을 잇기 : 됨 (예제만)

`examples/lean/mini/cris/MiniProof.lean` (687줄, 손으로 씀) 에 예제의 생성된 정의에 대한 증명을 처음으로 썼다. 생성기는 고치지 않았다. `MiniProofRun.lean` 이 정리마다 `#print axioms` 결과를 `#guard_msgs` 로 고정하고, `check.sh` 가 그것까지 돌려 "all proofs check" 로 끝난다.

증명한 것 (모두 `MiniTree.tree`, 즉 host 이벤트만 남은 닫힌 tree 에 대해서):

| 정리 | 뜻 | 종류 |
|---|---|---|
| `is_numeric_returns` | `Test.is_numeric b r` 이면 요청의 tree 가 `some r` 로 끝난다 | recursion 없음. `<|>` 와 `otherwise` (`¬ …Prior`) 가 있다 |
| `type_eq_returns` | `Test.Type_eq t t'` 이면 tree 가 `some ()` 로 끝난다 | recursion (leanprep 이 떼어 낸 `Type_eq_list` 와 서로 부름) |
| `width_returns` | `Test.width t n` 이면 tree 가 `some n` 으로 끝난다 | recursion, 결과 값이 있음 |
| `type_eq_fails` | `¬ Test.Type_eq t t'` 이면 본문이 `none` 으로 끝난다 (영원히 돌지 않는다) | 반대 방향 |
| `cast_returns` | `Test.Cast t_a t_b r` 이면 tree 가 `some r` 로 끝난다 | negative premise (`¬ Type_eq`) 와 `otherwise` (`¬ ∃ r, Cast_neqOk …`) 가 있다 |
| `…_never_stuck` | 위 relation 이 성립하면 tree 가 `NeverStuck` 이다 | Paco 로 정의한 predicate |
| `spin_never_stuck` | `Tau` 만 끝없이 이어지는 tree 는 `NeverStuck` 이다 | coinduction (`paco1_acc`) |
| `orElse_spin_never_stuck` | 앞 대안이 끝없이 도는 `a <|> b` 는 `b` 가 무엇이든 `NeverStuck` 이다 | coinduction |
| `type_eq_bool_int_stuck` | `Type_eq bool int` 의 tree 는 `NeverStuck` 이 아니다 | stuck 의 예 |

`#print axioms` 는 위 정리 모두 `[propext, Classical.choice, Quot.sound]` 이다 (Lean 자체 라이브러리의 세 axiom). `NeverStuck.of_returns` 하나는 axiom 에 기대지 않는다. `sorryAx` 는 없다. `sorry` 로 닫은 정리를 임시 파일에 써서 같은 검사에 넣으면 `sorryAx` 가 나와 검사가 실패하는 것도 확인했다.

증명의 짜임:

- `Runs tr value` 는 `call` 이벤트가 남아 있는 tree 가, 이벤트마다 그 요청의 본문으로 답했을 때 `value` 로 끝난다는 inductive predicate 다. `Runs.returns` 가 이것을 닫힌 tree 의 `Returns (unfold answer tr) value` 로 옮긴다. `itreeS` 의 `bind_ret_l`, `bind_tau`, `bind_vis`, `bind_bind`, `bind_ret_r`, `unfold_iter` 가 등식으로 있어서 `rw` 로 썼다.
- 생성기가 내는 모양마다 규칙을 하나씩 두었다: `RunsO.pure`, `failure`, `bind`, `bind_none`, `orElse_left`, `orElse_right`, `check_true`, `check_false`, `attempt`, `call`. 10개이고 정의와 합쳐 약 90줄이다.
- 정의마다의 증명은 `show RunsO (Exec.<정의> call …) …`, `unfold Exec.<정의>`, 그리고 본문의 줄마다 규칙 하나를 고르는 것이다. 처음에는 규칙을 손으로 적었고, 지금은 `run_body` tactic 이 고른다 (아래 "증명을 받칠 것"). 본문의 `if t matches … then` 과 `let P x := t | failure` 는 입력의 constructor 가 정해지면 Lean 이 계산으로 풀어서 따로 손대지 않았다.
- relation 의 evidence 에 대한 recursion 은 `mutual` 정리에서 `match holds with` 로 썼고, Lean 이 structural recursion 으로 받아들였다. `Test.type` (nested inductive type) 에 대한 recursion 도 같다.

생성된 모양이 증명에 준 영향 (이 예제에서 본 것만):

- **`OptionT` fallback 과 negative premise 는 반대 방향 증명을 요구한다.** `Cast` 의 `¬ Type_eq t_a t_b` premise 를 본문에서 쓰려면 `attempt (call Type_eq)` 가 `none` 을 낸다는 것, 곧 "relation 이 성립하지 않으면 본문이 실패로 **끝난다**" 를 먼저 증명해야 했다 (`type_eq_fails`). `otherwise` 절 (`¬ ∃ r, Cast_neqOk …`) 도 같아서 "앞 대안이 실패로 끝난다" 가 필요했고, 그러려면 리스트 쪽 본문이 모든 입력에서 결과를 낸다는 것 (`cast_list_total`) 까지 필요했다. 이 방향은 evidence 가 아니라 **입력의 구조에 대한 recursion**로 증명한다. 줄 수로는 `Type_eq` 의 앞 방향 약 35줄에 반대 방향 약 65줄, `Cast` 는 앞 방향 약 55줄에 반대 방향 약 85줄이다.
- **요청 펼치기는 부담이 아니었다.** 요청 하나에 `RunsO.call` 한 번이고, 보조 정의 (`Type_eq_list` 등) 는 정리 하나씩이 더 필요했다.
- **`h`, `h_1` 같은 hypothesis 이름은 쓰지 않았다.** `match holds with | .tuple same_length elements => …` 처럼 자리로 받아 이름을 새로 붙였다. 대신 constructor 이름 (`c0`, `c1`, `c2`, `otherwise`) 과 premise 의 순서에 기댄다. `dec` 의 절이 스펙에서 순서가 바뀌면 `c0`…이 바뀐다.
- **`deriving BEq` 에는 lemma 가 없다.** `SpecTec.check (baseType == baseType')` 를 지나려면 `baseType == baseType = true` 가 필요한데 `simp` 로 안 되고 `cases baseType <;> rfl` 로 했다. 다른 값끼리 `false` 인 것도 경우 나누기다. constructor 가 많거나 nested 타입에서는 이 방법이 안 통한다. `DecidableEq` 나 `LawfulBEq` 를 함께 내는 방법은 시험했고 대부분의 타입에서 안 된다 (아래 "증명을 받칠 것").
- **`do` 의 마지막 `let r ← call …; pure r` 은 Lean 이 `call …` 하나로 줄인다.** 증명의 줄 수가 본문의 글과 한 줄 어긋난다.
- **`<|>` 의 펼침은 정의 계산으로 안 맞아서** `OptionT.run_orElse` 로 다시 썼다. 규칙 두 개 안에서만 필요했다.

안 한 것:

- `MiniCris.tree` (CRIS `iEvent`, `ULift`, UB/NB 가 붙은 판) 위에서는 증명하지 않았다. `CRIS.ctx_refines` 와 `wsim` 도 쓰지 않았다.
- **(이 예제에서는) 생성된 정의에 대한 coinduction 증명은 없다. 두 번째 예제에서 했다 (아래 "loop 가 있는 예제 언어의 soundness").** 예제에 끝없이 도는 정의가 없어서, coinduction 은 손으로 만든 `spin` 에서만 썼다. 위 `…_never_stuck` 은 "끝난다" 에서 따라 나온 것이다.
- host 가 답하는 요청이 있는 본문은 다루지 않았다 (`Runs` 에 host 이벤트 constructor 가 없다). 예제의 본문은 host 를 부르지 않는다.
- 실행이 낸 결과가 relation 을 만족한다는 방향 (`Runs … (some r) → relation`) 은 일반적으로 증명하지 않았다. `cast_total` 안에서 `OK` 인 경우만 썼다.
- 전체 스펙의 정의에 대한 증명은 하나도 없다.

### 증명을 받칠 것 — tactic, `==`, 되돌아가는 곳의 수

**규칙을 고르는 tactic `run_body`.** `MiniProof.lean` 에 `macro_rules` 로 썼다 (약 40줄). 먼저 `simp only` 로 constructor 가 정해진 `if` 와 패턴을 줄이고, 규칙 10개를 차례로 시도한다. 성공하는 읽기 (`bind`, `orElse_left`) 를 실패하는 읽기 (`bind_none`, `orElse_right`) 보다 먼저 시도하고, 요청은 문맥의 hypothesis `Runs (body req) result` 로 닫는다. 그래서 정의마다의 증명은 "이 본문이 부르는 요청에 대한 사실을 `have` 로 적고 `run_body`" 가 된다. 손으로 규칙을 적던 74줄이 `run_body` 42곳으로 바뀌었고, 파일 전체 검사는 1.7초다.

쓰면서 걸린 것:

- 규칙을 기본 투명도로 맞춰 보게 두면 탐색이 끝나지 않았다 (5분 제한에 걸림). `with_reducible_and_instances` 로 모양만 보게 했다. 인스턴스까지는 펼쳐야 한다: 본문의 `pure` 는 `Alternative` 를 거쳐 오고 규칙의 `pure` 는 `Monad` 를 거쳐 온다.
- `SpecTec.check` 의 조건은 `rfl`, `assumption`, `simp [*]` 순으로 닫는다. 이것으로 안 닫히는 조건 (예: `==` 의 reflexivity, `List.all …`) 은 증명하는 쪽이 `have` 로 넣어 준다.
- 본문에 대한 사실이 아니라 relation 에 대한 추론 (경우 나누기, 모순 찾기, `by_cases`) 은 그대로 손으로 쓴다.

**생성된 타입의 `==`.** Lean v4.36.0 에서 시험한 결과:

| 타입의 모양 | `deriving DecidableEq` | `deriving BEq, ReflBEq, LawfulBEq` |
|---|---|---|
| recursion 없는 `inductive`, `structure` | 됨 | 됨 |
| 서로 recursion (`mutual`), nested 아님 | 됨 | 안 됨 ("mutual inductives is not supported") |
| nested (자기 자신이 `List` 안에 나옴) | 안 됨 | 안 됨 ("nested inductives is not supported") |

전체 스펙 출력의 사본에서 `mutual` 밖의 타입 367개 (전체 509개 중) 에 `ReflBEq, LawfulBEq` 를 붙여 타입 파일만 빌드하고, 실패한 타입을 되돌리며 12번 반복했다 (5분 4초). 12번째에도 14개가 실패해서 끝까지 수렴하지 않았다. 그때 lemma 가 붙어 있던 타입은 122개이므로, **자동 유도로 lemma 를 받는 타입은 509개 중 많아야 108개**다. 실패의 대부분은 필드 타입이 lemma 를 받지 못해 따라 실패하는 것이다 (스펙의 타입 대부분이 리스트를 거쳐 서로 얽혀 있다).

그래서 생성기는 고치지 않았다. `deriving` 한 줄로는 해결되지 않고, 생성기가 타입마다 reflexivity 증명을 직접 내거나 (nested 타입은 structural recursion 으로 쓸 수 있다, 예제의 `type_eq_fails` 가 `Test.type` 에 대해 그렇게 했다), 본문이 `==` 대신 다른 것을 쓰게 해야 한다. 어느 쪽도 해 보지 않았다. 전체 스펙 본문에서 `==` 는 478번 나오고, 그중 245번은 길이 비교가 있는 줄이다 (`Nat` 이라 lemma 가 있다).

**되돌아가는 곳이 요구하는 것 (전체 스펙을 센 결과).** 현재 생성기의 전체 스펙 출력에서 본문 1,040개를 읽어 셌다 (스크립트는 남기지 않았다).

| 무엇 | 수 |
|---|---|
| `SpecTec.attempt` (negative premise, "성립하면" 조건) | 46곳, 불리는 정의 14개 |
| 그 14개와 그것들이 부르는 정의 | 15개, 모두 `Type_alpha` 계열 (`04-typops`) |
| `<|>` 가 있는 정의 | 136개 (`21-eval` 31, `08-irops` 21, `05-valops` 18, …) |
| 마지막 `<|>` 앞에서 불리는 정의 | 320개 |
| 서로 recursion 하는 가장 큰 묶음 | 50개, 모두 `21-eval` |
| 그 50개 중 `<|>` 가 있는 것 | 21개 (`Eval_Expr`, `Eval_Stmt`, `Eval_Call`, `Eval_ForThreeClauseStmt`, …) |
| 그 50개 중 마지막 `<|>` 앞에서 불리는 것 | 28개 |

읽는 법:

- **"실패로 끝난다" 를 증명해야 하는 곳은 `attempt` 의 46곳이고, 대상은 `Type_alpha` 계열 15개 정의뿐이다.** 타입의 구조를 따라 내려가는 정의라서 예제의 `type_eq_fails` 와 같은 방식이 통할 것으로 본다. 해 보지 않았다.
- **`<|>` 는 다르다. 앞 대안이 끝난다는 증명은 필요하지 않고, 할 수도 없다.** 실행 규칙 (`Eval_Stmt` 등) 은 영원히 돌 수 있는데 그것들이 `<|>` 앞에 놓여 있다. 앞 대안이 영원히 돌면 `a <|> b` 전체가 영원히 도는 tree 고, 그것은 stuck 이 아니다 (손으로 만든 tree 에 대해 `orElse_spin_never_stuck` 로 증명했다). 필요한 것은 "앞 대안이 **실패로 끝났다면** 그때 뒤 대안이 stuck 이 되지 않는다" 이다. 예제에서 쓴 `Runs` (끝남을 말하는 inductive predicate) 로는 이것을 쓸 수 없고, 결과가 `some v` 일 때와 `none` 일 때를 각각 말하는 **coinductive** predicate 이 있어야 한다. 예제의 "첫 증명" 절에서 `Cast` 에 쓴 방식 (앞 대안이 실패로 끝남을 증명) 은 끝나는 정의에만 통한다.
- 앞 대안이 host 에 물은 뒤에 실패하면 뒤 대안이 같은 것을 다시 묻는다. host 에 대한 가정이 "같은 물음에 같은 답" 을 포함해야 하는지는 따져 보지 않았다.

### loop 가 있는 예제 언어의 soundness : 됨 (예제만)

`examples/lean/loop/` 에 두 번째 예제를 두었다. `Loop.spectec` (142줄) 은 타입 검사 (`Expr_ok`, `Stmt_ok`) 와 실행 (`Eval_expr`, `Eval_stmt`) 을 가진 작은 언어다. 식은 `LIT`, `READ` (host 에 묻는다), `NOT`, `LT`, 문장은 `SKIP`, `SEQ`, `IF`, `WHILE`, `TRY` 다. `Loop/` 와 `SpecTec/` 는 `bin/p4spectec lean examples/lean/loop/Loop.spectec -o examples/lean/loop --root Loop` 의 출력 그대로다. 생성기는 고치지 않았다.

증명은 `examples/lean/loop/cris/LoopProof.lean` (599줄, 손으로 씀) 에 있다. 확인은 `examples/lean/loop/cris/check.sh /root/leangen-retry/cris-try` 이고 "all proofs check" 로 끝난다 (이미 빌드된 상태에서 약 3초).

**증명한 정리.**

| 정리 | 말하는 것 |
|---|---|
| `stmt_sound` | `Stmt_ok s` 이면 `Eval_stmt s` 의 닫힌 tree 는, 끝난다면 `some ()` 로 끝난다. host 가 `read` 에 어떤 값을 답하든 성립한다 |
| `expr_sound` | `Expr_ok e t` 이면 `Eval_expr e` 의 닫힌 tree 는, 끝난다면 타입 `t` 의 값으로 끝난다 |
| `forever_sound` | `WHILE true SKIP` 은 타입 검사를 통과하므로 위 정리가 적용된다 (이 tree 는 끝나지 않는다) |

`#print axioms` 는 넷 (`stmt_sound`, `expr_sound`, `forever_sound`, `SatO.close`) 모두 `[propext, Classical.choice, Quot.sound]` 이다. `sorryAx` 없음, 새 axiom 없음. `LoopProofRun.lean` 이 `#guard_msgs` 로 고정한다. `Classical.choice` 는 `by_cases` (타입 검사를 통과했는지로 나눔) 에서 온다.

"끝난다면" 이 붙는 것이 첫 증명과의 차이다. 첫 증명의 `Runs` 는 "이 값으로 끝난다" 를 말하는 inductive predicate 라서 끝나지 않는 `WHILE` 에는 쓸 수 없었다.

**predicate 와 구조.**

- `SatO post tr` : `call` 이 남아 있는 tree 가, 끝난다면 결과가 `post` 를 만족한다. 단 `call req` 의 답은 그 요청의 계약 `Post req` 안에 있다고 가정한다. `Sat post tr` 는 `call` 이 없는 닫힌 tree 에 대한 같은 것이다. 둘 다 Paco 의 `paco1` 로 정의한 coinductive predicate 다.
- `SatO.bind` : 앞 tree 가 `mid` 안에서 끝나고, 거기서부터 뒤가 `post` 안에서 끝나면, 이어 붙인 것도 그렇다.
- `SatO.close` : **모든 본문이 자기 요청의 계약을 지키면** (`body_keeps`), 열린 tree 의 성질이 닫힌 tree 로 넘어간다. recursion 은 여기서 한 번만 다룬다. 본문을 증명할 때는 자기 자신을 다시 부르는 `call` 도 계약을 그냥 가정하고 쓴다 (`WHILE` 이 자신을 다시 부르는 곳이 그렇다). 이것이 성립하는 까닭은 성질이 "끝난다면" 이기 때문이다.
- 계약 : `ExprPost e result := ∀ t, Expr_ok e t → ∃ value, result = some value ∧ ValOk value t`, `StmtPost s result := Stmt_ok s → result = some ()`. 타입 검사를 통과하지 못한 입력에는 아무것도 약속하지 않는다.
- host 에 대한 가정 `HostOk` : `read` 에 답을 한다 (`none` 이 아니다). 값이 무엇인지, 같은 물음에 같은 답을 하는지는 가정하지 않는다.

**본문용 rule 과 tactic.** `Holds x post` (본문 `x` 가 끝난다면 결과가 `post` 를 만족) 에 대한 rule 을 생성기가 내는 모양마다 하나씩 두었다 (`pure`, `failure`, `bind`, `orElse`, `check`, `attempt`, `call`, `host`, `any`). 첫 증명의 rule 과 달리 **원하는 성질에서 거꾸로** 읽는다: `bind` 의 가정은 "앞부분이 값으로 끝나면 거기서 뒤가 성립하고, 실패로 끝나면 `post none` 이다" 하나다. 그래서 중간 결과를 미리 알 필요가 없고, tactic `run_wp` 는 본문을 끝까지 따라가다가 요청에서만 멈춘다. 증명하는 쪽은 거기서 "이 요청의 계약이 주는 것" 만 적는다. 두 본문 (식 4갈래, 문장 6갈래) 의 증명은 합쳐 약 130줄이다.

**생성된 모양에서 본 것.**

- `IF` 의 두 rule (`cond-true`, `cond-false`) 은 조건식의 premise 가 같아서 **하나로 합쳐져 나온다**: 조건을 한 번만 계산하고 `if val == BV true then … else if val == BV false then … else failure` 로 갈라진다. `<|>` 도 없고 host 에 다시 묻지도 않는다. 전체 스펙의 `Eval_Stmt` 에서 P4 의 `if` 문도 같은 모양이다 (조건식 `call` 이 `<|>` 앞에 한 번 나온다. 전체 스펙 출력에서 그 부분만 읽어 확인했다).
- `TRY` 는 일부러 첫 premise 가 다른 두 rule 로 써서 `<|>` 가 나오게 했다. 타입 규칙은 뒤쪽 문장만 검사한다. 앞 대안에 대해서는 아무것도 증명하지 않았다: 값으로 끝나면 그것으로 끝, 실패로 끝나면 뒤 대안이 계약대로 성공, 끝나지 않으면 전체가 끝나지 않는다. 이 세 경우가 `Holds.orElse` rule 하나에 들어 있다.
- 결과가 없는 relation (`Eval_stmt`) 의 호출은 `attempt` 와 `check (isSome o)` 로 싸여 나온다. rule 로 그대로 처리됐다.
- `val == BV true` 는 `deriving BEq` 의 `==` 다. 값을 `cases` 로 constructor 까지 정한 뒤에는 `simp (config := { decide := true })` 가 계산으로 풀었다. lemma 는 필요 없었다. 이 타입은 nested 가 아니다. 전체 스펙의 nested 타입에서도 계산으로 풀리는지는 해 보지 않았다.

**실제로 다른 tree 들인지.** `LoopProofRun.lean` 의 `#guard` 7개가 닫힌 tree 를 200걸음까지 따라가 본다: 타입 검사를 통과하고 끝나는 것 (`some (some ())`), host 가 `true` 만 답해 끝나지 않는 `WHILE (READ 0) SKIP` 과 `WHILE true SKIP` (200걸음 안에 안 끝남), 타입 검사를 통과하지 못하는 `IF 0 …` (`some none`, 실패), 앞 대안이 실패하는 `TRY` (성공), 앞 대안이 끝나지 않는 `TRY` (안 끝남).

**하지 않은 것.**

- 이 언어에는 상태가 없다. 변수, 저장소, 환경이 없어서 invariant 는 "값이 타입에 맞다" 뿐이다. P4 에서는 실행 문맥 (`EC`, `ARCH`) 에 대한 invariant 가 계약에 들어가야 한다.
- relation 과의 관계는 증명하지 않았다. `Eval_stmt s` (relation) 가 성립하면 tree 가 끝난다거나, tree 가 `some ()` 로 끝나면 relation 이 성립한다는 정리는 없다. 증명한 것은 타입 검사와 실행 tree 사이의 것이다. relation 쪽의 `read` 는 `opaque Loop.read` 이고 실행 쪽은 host 에 묻는다. 둘을 이으려면 "host 의 답이 `Loop.read n` 이다" 를 가정해야 한다.
- UB/NB 가 붙은 판 (`MiniCris.tree` 에 해당하는 것) 으로는 옮기지 않았다. `ctx_refines`, `wsim` 도 쓰지 않았다.
- 계약과 `body_keeps` 는 손으로 썼다. 요청이 3개라서 됐다. 전체 스펙은 요청이 1,040개다.
- `LoopTree.lean` 은 `MiniTree.lean` 을 이름만 바꾼 사본이다. 두 예제가 같은 이름 `Exec.Req` 를 내기 때문에 한 프로젝트에 넣을 수 없었다.

### 전체 스펙에서의 증명 : 전제 없는 303개 + 계약을 쓴 17개 (주 정리는 아직 없음)

`examples/lean/spec-proof/` 에 전체 스펙의 생성된 실행 정의에 대한 증명 프로젝트를 두었다. 전체 스펙 출력은 커밋하지 않으므로, 프로젝트는 `bin/p4spectec lean spec -o DIR` 의 출력 디렉터리를 `Spec` 이라는 링크로 받는다. 생성기는 고치지 않았다.

```sh
bin/p4spectec lean spec -o /root/leangen-retry/spec-lean && (cd /root/leangen-retry/spec-lean && lake build)   # 1분 26초
./examples/lean/spec-proof/check.sh /root/leangen-retry/cris-try /root/leangen-retry/spec-lean                 # "all proofs check"
```

`check.sh` 는 처음부터 빌드하면 `Hand.lean` 에 47초, 나머지에 약 20초가 든다.

**있는 것.**

| 파일 | 무엇 |
|---|---|
| `SpecProof/Tree.lean`, `SpecProof/Sat.lean` (손으로 씀, 74 + 386줄) | loop 예제의 tree, coinductive predicate `SatO`/`Sat`, `SatO.close`, 본문용 rule 을 요청 타입에 대해 일반화한 것. `Exec.Req` 가 무엇이든 쓴다 |
| `SpecProof/P4/Body.lean` (손으로 씀) | 전체 스펙의 `body`, host 가정 `HostOk` (아무것도 가정하지 않음) 와 `HostAnswers` (host 가 답은 한다), tactic `total_steps`, `total_body`, `total_diag` |
| `SpecProof/P4/Contract.lean` (손으로 씀, 152줄) | 손으로 쓴 계약. 값의 `Kind` 와 `kindOf`, 연산마다 `post_…` |
| `SpecProof/P4/Hand.lean` (손으로 씀, 183줄) | 그 계약을 본문이 지킨다는 증명 17개 (`keeps_…`) 와 tactic `kind_close` |
| `hand.txt` | 계약을 손으로 쓴 정의 17개의 이름 |
| `sweep.py`, `sweep.sh` | 정의마다 정리 하나를 써서 시도하고, 실패한 것을 빼고 다시 시도하기를 실패가 없을 때까지 반복한다 |
| `diag.sh` | 닫지 못한 갈래를 모두 찍는 판 (`LEAF 정의이름 ⊢ goal ◂ 마지막 가설들`) |
| `total.txt` (303줄), `local.txt` (502줄) | 반복의 결과 |
| `SpecProof/P4/Sound.lean` (손으로 씀) | 아래 정리 |

`Post.lean`, `Total/*.lean`, `Keeps.lean` 은 `sweep.py` 가 `total.txt`, `hand.txt` 와 스펙 출력에서 다시 쓰는 파일이라 커밋하지 않았다 (`check.sh` 가 쓴다).

**증명한 정리.**

```lean
theorem body_keeps {A : Type} (req : Exec.Req A) : SatO HostOk Post (Post req) (body req)
theorem tree_keeps {A : Type} (req : Exec.Req A) : Sat HostOk (Post req) (tree body req)
theorem un_op_sound (unop : P4.unop) (value : IR.value) :
    Sat HostOk (post_ValOps_un_op unop value) (tree body (Exec.Req.ValOps (Exec.Req_ValOps.un_op unop value)))
theorem bin_plus_sound (value_l value_r : IR.value) :
    Sat HostOk (post_ValOps_bin_plus value_l value_r) (tree body (Exec.Req.ValOps (Exec.Req_ValOps.bin_plus value_l value_r)))
```

`Post req result` 는 요청마다 셋 중 하나다.

- `total.txt` 의 303개 정의: `result.isSome = true`. 즉 **어떤 입력에 대해서도, host 가 무엇을 답하든 (답하지 않아도), 닫힌 실행 tree 가 실패로 끝나지 않는다.** 끝나지 않을 수는 있다.
- `hand.txt` 의 17개 정의: `Contract.lean` 에 쓴 계약. 아래에 적는다.
- 나머지 720개: `True` (아무 약속 없음).

`#print axioms` 는 `body_keeps`, `tree_keeps`, `evalCtx_enter_total`, `un_op_sound`, `bin_plus_sound`, `sound_of_keeps` 모두 `[propext, Classical.choice, Quot.sound]` 이다. `sorryAx` 없음, 새 axiom 없음. 생성된 스펙의 `axiom` 10개에도 의존하지 않는다. `main_soundness` 만 다르다 (아래). `SpecProofRun.lean` 이 고정한다.

이것은 soundness 정리가 아니다. 타입 검사를 통과한 프로그램에 대한 정리가 아니다. P4 프로그램을 실행하는 정의 (`Eval_Stmt`, `Eval_Expr`, `V1model_Parser` 등) 는 303개에도 17개에도 없다.

**주 정리 (서술만, 증명은 `sorry`).** `SpecProof/P4/Main.lean` 에 썼다. 생성된 정의는 건드리지 않고, 정리와 가정은 모두 `examples/lean/spec-proof/SpecProof/` 아래의 별도 파일에 있다.

```lean
theorem main_soundness {program : P4.p4program} {ir : IR.p4programIR}
    (typed : Typing.Program program ir) (restrict : Restrict.Program program ir) :
    Sound ir := by
  sorry
```

- `Typing.Program` 은 스펙의 `relation Program` 에서 생성된 것 그대로다.
- `Sound ir := ∃ Inv, SoundWith ir Inv`. `SoundWith` 는 둘을 말한다. (1) `V1model.Init ir` 의 tree 는 실패하지 않고, 끝나면 invariant `Inv` 를 만족하는 상태 `(EC, ARCH)` 를 낸다. (2) `Inv` 를 만족하는 상태에서 시작한 pipeline 의 entry (`Init_packet_in`, `Init_packet_out`, `Init_globals`, `Setup_preserved_meta_fields`, `Parser`, `Verify`, `Ingress`, `Egress`, `Check`, `Deparse`) 는 실패하지 않고, 끝나면 다시 `Inv` 를 만족하는 상태를 낸다. 끝나지 않는 실행도 허용한다 (`Sat` 가 coinductive predicate 이므로).
- 이렇게 쓴 이유: 스펙에는 pipeline 전체를 묶는 relation 이 없다. 단계들을 어떤 순서로 부르는지는 simulator 의 Rust 코드 (`sim/src/arch/v1model/target/pipe.rs`) 가 정한다. 그 순서를 Lean 에 손으로 옮겨 적지 않고, "어떤 순서로 불러도" 로 썼다. `Inv` 를 무엇으로 둘지는 증명이 정한다 (`∃`).
- **`#print axioms main_soundness`**: `[propext, sorryAx, Classical.choice, Quot.sound, Stdlib.add_map, Stdlib.adds_map, Stdlib.diff_set, Stdlib.union_set, Stdlib.unions_set, Stdlib.update_map]`. `sorryAx` 가 있으므로 증명된 것이 아니다. `Stdlib.*` 여섯은 생성된 스펙의 `axiom` 이고, 서술에 쓴 `Typing.Program` 이 그것들에 의존해서 나온다.
- `theorem sound_of_keeps` 는 증명했다 (`[propext, Classical.choice, Quot.sound]`). 주 정리에 남은 일이 무엇인지 말한다: 모든 정의에 대한 계약 `Post` 를 하나 잡아, 생성된 본문이 모두 그것을 지키고, entry 에서 그 계약이 `Inv` 를 준다는 것을 보이면 `SoundWith ir Inv` 다. 지금의 `Post` (303 + 17) 는 이 조건에 한참 못 미친다.

**가정을 두는 파일 `SpecProof/P4/Restrict.lean`.** 기존 증명의 `hRestrict` 자리다. 주 정리의 범위를 좁혀야 할 때 고치는 파일은 이것 하나다. 지금은 셋 다 비어 있다 (아무 조건 없음).

| 이름 | 무엇 | 지금 |
|---|---|---|
| `Restrict.Program program ir` | 타입 검사 통과 외에 프로그램에 요구할 조건. `structure` 이고 조건 하나가 field 하나 | field 없음 |
| `Restrict.Host` | host 가 답하는 것에 대한 가정 (extern 호출, 집합·맵 연산) | `True` |
| `Restrict.Packet objectState` | target 이 pipeline 에 넘기는 packet object 에 대한 가정 | `True` |

`Restrict.Host` 가 `True` 인 채로는 주 정리가 거짓일 가능성이 높다 (extern 이 타입에 맞지 않는 값을 답해도 되므로). 확인하지는 않았다. `Init_globals` 의 port 와 `Setup_preserved_meta_fields` 의 index 에는 가정을 두는 자리를 만들지 않았다.

**생성된 정의는 그대로 둔다.** 증명 프로젝트는 생성기의 출력 디렉터리를 `Spec` 이라는 링크로 읽기만 한다. `check.sh` 는 시작할 때 `bin/p4spectec lean spec` 을 새로 돌려 그 출력과 `SPEC_DIR` 을 `diff -r` 로 비교하고, 다르면 멈춘다 (`.lake` 와 `lake-manifest.json` 제외).

**손으로 쓴 계약 17개.** 전제 없이는 실패할 수 있는 정의에 "입력이 이러하면 실패하지 않고 결과가 이러하다" 를 붙이는 첫 시도다. 스펙에는 값이 타입에 맞다는 relation 이 없으므로, 값의 겉모양만 보는 `Kind` (`bool`, `int`, `bit w`, `sint w`) 와 `kindOf : IR.value → Option Kind` 를 Lean 에 손으로 정의했다. 이것은 스펙의 개념이 아니라 우리가 넣은 것이고, 타입 (`typeIR`) 과는 아직 연결하지 않았다.

| 정의 | 계약 |
|---|---|
| `un_lnot` | `bool` 이면 `bool` 을 낸다 |
| `un_plus`, `un_minus` | 수 (`int`, `bit w`, `sint w`) 이면 같은 kind 를 낸다 |
| `un_bnot` | 폭이 있는 수 (`bit w`, `sint w`) 이면 같은 kind 를 낸다 |
| `un_op` | 연산자가 받는 kind 이면 같은 kind 를 낸다. 위 넷의 계약을 써서 증명 |
| `bin_plus`, `bin_minus`, `bin_mul` | 두 값이 같은 kind 의 수이면 그 kind 를 낸다 |
| `bin_band`, `bin_bxor`, `bin_bor` | 두 값이 같은 kind 이고 폭이 있으면 그 kind 를 낸다 |
| `bin_satplus`, `bin_satminus` | 두 값이 같은 kind 이고, `bit w` 이거나 **`sint w` 이면서 `1 ≤ w`** 이면 그 kind 를 낸다 |
| `bin_le`, `bin_ge`, `bin_lt`, `bin_gt` | 두 값이 같은 kind 의 수이면 실패하지 않는다 |

증명은 모두 `unfold` → `total_steps` → `kind_close` 세 줄이다. 계약이 있는 요청을 부르는 본문도 같은 tactic 이 닫는다 (`un_op`): `sweep.py` 가 계약마다 `Post (요청) result = post_… result` 라는 rewrite rule 을 써 주고, `kind_close` 가 그것으로 가설을 푼다.

**증명이 짚은 스펙의 자리 둘.**

- `$bin_satplus(w S i_l, w S i_r)`, `$bin_satminus` 의 signed rule 은 `-- if w' = $(w - 1)` 을 nat 에서 계산한다. `w = 0` 이면 이 premise 가 성립하지 않아 어느 rule 도 적용되지 않는다. 처음에 "폭이 있으면" 으로 쓴 계약이 정확히 이 갈래에서 닫히지 않았고, `1 ≤ w` 를 넣자 닫혔다. `int<0>` 이 타입 검사에서 막히는지는 확인하지 않았다. 막힌다면 soundness 증명에서 그 사실이 여기로 전달되어야 한다.
- `$bin_div`, `$bin_mod` 는 "같은 kind 의 수이면" 만으로는 계약이 성립하지 않았다. 닫히지 않은 갈래의 가설은 `(i_r != 0) = false`, 즉 나누는 수가 0 인 경우다. 이 둘의 계약은 쓰지 않았다.

**반복이 한 일.** 처음에는 1,040개 모두를 후보로 두고, 각 정의의 본문이 "호출하는 다른 후보는 실패하지 않는다" 는 가정 아래에서 실패하지 않음을 tactic 으로 시도한다. 실패한 후보를 빼면 그것을 부르던 정의의 가정이 약해지므로 다시 돌린다. 5번 만에 멈췄다 (남은 후보 수 538 → 353 → 306 → 303 → 303, 전체 1분 13초, 32코어). 마지막 판은 가정이 순환해도 맞다: `SatO.close` 가 그 순환을 coinduction 으로 닫는다.

**앞서 적었던 수의 정정.** 이 절의 앞 판은 "첫 판 실패 336개, 나머지 404개, `Eval` 69개 중 첫 판 실패는 7개" 라고 적었다. 틀렸다. Lean 은 파일 하나에서 오류를 100개까지만 알리므로, 오류 줄로 실패를 세던 `sweep.sh` 는 첫 판의 실패를 적게 셌다 (그래서 반복도 9번, 25번씩 걸렸다). 지금 `sweep.sh` 는 닫지 못한 갈래를 tactic 이 직접 찍게 하고 (`total_diag`) 그 줄로 센다. 마지막 판은 오류가 0개일 때만 끝나므로 최종 목록 (그때 300개, 지금 303개) 은 그때도 맞았다.

**나눠 보면.**

| 묶음 | 수 | 뜻 |
|---|---|---|
| 증명됨 (`total.txt`) | 303 | 전제 없이 실패하지 않는다 |
| 첫 판에서 실패 (`local.txt`) | 502 | 다른 정의가 모두 실패하지 않는다고 가정해도 tactic 이 닫지 못한 갈래가 있다. 자기 본문 안에서 실패할 수 있거나, tactic 이 약해서다. 손으로 계약을 쓴 17개 중 16개가 여기서 나왔다 |
| 나머지 | 235 | 첫 판은 통과했다. 실패한다면 부르는 정의가 실패해서다 |

모듈별 (전체 / 증명됨 / 첫 판 실패 / 나머지): `Stdlib` 26/14/9/3, `P4` 4/2/2/0, `IR` 11/8/3/0, `TypOps` 33/13/17/3, `ValOps` 72/4/58/10, `Overload` 12/6/6/0, `Anno` 4/3/1/0, `IROps` 203/59/121/23, `TypCtx` 5/4/1/0, `Cast` 10/3/4/3, `Typing` 2/1/1/0, `Dynamic` 14/11/1/2, `InstCtx` 25/8/15/2, `Inst` 51/3/21/27, `EvalCtx` 27/15/10/2, `ChoiceInit` 1/0/0/1, `ChoiceTable` 1/0/1/0, `Eval` 69/3/56/10, `Arch` 22/4/16/2, `V1model` 29/3/25/1, `Ebpf` 10/0/10/0, `Psa` 51/0/42/9, `LeanPrep` (떼어 낸 보조 정의) 358/139/82/137.

읽는 법: `Eval` 의 69개 중 **56개가 자기 본문 안에 닫지 못한 갈래를 가진다.** 타입 검사에서 오는 전제는 대부분의 `Eval` 정의에 직접 필요하다. 전달만 하면 되는 것은 10개다 (`Eval_Block`, `Eval_BlockElementStmt`, `Eval_ParserBlock`, `Eval_ParserTransition`, `Eval_ConstDecl`, `Eval_Copy_out`, `Eval_match_keyset`, `Eval_Eval_keyset`, `Eval_ForUpdateStmt`, `Eval_Switch_table`). 이 구분은 tactic 의 결과이지 손으로 확인한 것이 아니다.

**닫지 못한 갈래의 종류.** `diag.sh` 로 갈래를 모두 찍어 마지막 가설의 꼴로 갈랐다 (tactic 을 마지막으로 고치기 직전의 판: 갈래 2,057개, 정의 494개. 한 정의가 여러 종류에 걸린다).

| 마지막 가설의 꼴 | 갈래 | 정의 | 뜻 |
|---|---|---|---|
| `… = none` (찾기 실패 등 `Option`) | 465 | 161 | map 에서 이름을 못 찾음, `find_map` 실패 등. 문맥 invariant 가 필요한 자리 |
| 어떤 constructor 도 아님 | 369 | 191 | 값이나 타입이 기대한 꼴이 아님. 값 typing 이 필요한 자리 |
| list 길이 조건 | 266 | 125 | `mapM` rule 이 길이 정보를 버려서 생기는 것이 섞여 있다 (tactic 쪽) |
| `==`/`!=` 조건 | 99 | 46 | 서로 보완인 두 갈래임을 보이지 못한 것이 섞여 있다 (tactic 쪽) |
| 부른 요청이 `none` 을 답함 | 75 | 26 | host 요청, 계약이 `True` 인 요청 |
| 산술 조건 | 22 | 14 | 0 으로 나누기, 범위 등 |
| 그 밖 | 761 | 241 | 가르지 못함 |

시간 초과나 tactic 오류로 빠진 정의는 약 10개다 (`Eval_Expr`, `Eval_Stmt`, `Eval_Call`, `Eval_Callee`, `Inst_Expr`, `Inst_Constructor`, `Arch_cast_control_plane`, `IROps_lift_instantiationIR`, `TypOps_Type_alpha` 등). 이들은 "실패할 수 있다" 가 아니라 "시간 안에 끝나지 않았다" 다.

**host 가 답한다고 가정한 판.** `./sweep.sh SPEC_DIR HostAnswers` 는 host 에 묻는 12개 요청 (`Stdlib` 의 집합·맵 연산 7개, `ExternFunctionCall` 2개, `ExternMethodCall`, `init_objectState`, `init_archState`) 이 답은 한다고 가정한다 (답의 내용은 가정하지 않는다). 결과는 307개, `HostOk` 판보다 4개 많다 (6번 만에 멈춤. 손으로 쓴 계약을 넣기 전에, 프로젝트를 복사한 곳에서 돌리고 `lake build` 까지 확인). host 를 믿는 것만으로는 거의 늘지 않는다. 커밋한 `total.txt` 는 `HostOk` 판의 것이다.

**tactic `total_body` 가 하는 일과 못 하는 일.**

- `Holds` rule 로 본문을 따라가고, `if`/`match` 마다 `split` 하고, 요청에서는 계약만 쓴다. 갈래 끝의 `failure` 는 그 갈래의 가설이 모순임을 보여야 닫힌다. 가설이 "`x` 는 constructor `C` 가 아니다" 꼴로 쌓이므로, 그런 변수를 찾아 `cases` 하는 작은 tactic (`cases_refuted`, Lean meta) 을 썼다. 변수가 다른 항 안에 있어도 찾고, 4번까지 겹쳐 가른다.
- `List.mapM` 은 "각 단계가 실패하지 않으면 전체도 실패하지 않는다" 는 rule 하나로 처리한다 (`Holds.mapM_total`). 결과 list 에 대한 정보 (길이 등) 는 버린다. 그래서 뒤에서 그 길이를 검사하는 본문은 닫지 못한다.
- 산술 조건, `List.zip` 뒤의 길이 조건, `==` 로 갈라지는 두 갈래가 서로 보완임을 보이는 일은 하지 않는다 (`simp` 가 푸는 만큼만). 생성된 타입의 `==` 는 `deriving BEq` 라 `=` 와의 연결이 없다 (509개 타입 중 많아야 108개만 `LawfulBEq` 를 derive 할 수 있었다).
- 정의 하나에 `maxHeartbeats 200000`. 넘으면 실패로 센다.

**하지 않은 것.**

- soundness 주 정리. 그러려면 `Kind` 를 타입 (`typeIR`) 과 잇는 "값이 타입에 맞다" 와, 실행 문맥이 타입 문맥과 맞는다는 invariant 를 Lean 에 정의하고, `Eval_Expr` 에 "타입이 붙은 식이고 문맥이 맞으면 실패하지 않고 그 타입의 값을 낸다" 는 계약을 써야 한다. 스펙에는 둘 다 없다 (`spec/` 에서 찾아봤다).
- `ValOps` 의 나머지 계약: `bin_div`, `bin_mod`, `bin_shl`, `bin_shr`, `bin_eq`, `bin_ne`, `bin_concat`, 그것들을 부르는 `bin_op`, `cast_op` 계열, bit slice. struct/header 등 `Kind` 가 아직 다루지 않는 값.
- list 길이를 보존하는 `mapM` rule, `==` 보완 갈래, 시간 초과 정의 약 10개.

## 5. 대응표

### 5.1 AL (P1–P3 뒤) → Lean relation

| AL | Lean |
|---|---|
| `syntax` variant | `inductive T : Type`, 경우마다 constructor |
| `syntax` struct | `structure` (recursion 에 낀 struct 는 constructor `mk_` 하나인 `inductive` 와 필드 함수) |
| `syntax` 별칭 | `abbrev` (`mutual` 블록 안에서 쓰이면 펼친다) |
| extern `syntax` | `opaque T : Type` + `opaque T.beq` + `instance : BEq T` |
| 타입 파라미터 | `(K : Type)` |
| `dec`/`def` 함수 | `inductive Mod.f : 입력… → 결과 → Prop`, 절마다 constructor (`c0`, `c1`, …). Lean `def` 는 쓰지 않는다 |
| table 함수 | 같은 모양, 행마다 constructor |
| `relation`/`rule` | `inductive Mod.R : 입력… → 출력… → Prop`, 규칙 경로마다 constructor (규칙 이름) |
| 규칙 premise `R: …` | hypothesis `(h : Mod.R 인자…)` |
| 식 안의 함수 호출 `$f(e)` | 새 변수 `c_0` 과 hypothesis `(h : Mod.f e c_0)` |
| `if` 조건 | 명제. `=`, `∧`, `∨`, `¬`, 비교는 `<` 등. 값으로 쓰인 조건은 `= true` |
| `let 패턴 = x` | premise 를 지우고 `x` 자리에 패턴을 쓴다 (`inline.rs`). 못 하면 등식 hypothesis |
| 모양 검사 `x matches C` | 인자 없는 모양이면 대입, 아니면 `∃ a, x = C a` (`inline.rs` 가 대부분 없앤다) |
| 반복 premise `(P)*` | `∀ a b, (a, b) ∈ List.zip as bs → P` 와 길이 등식 |
| 반복 식 `e*` | `List.map (fun (a, b) => e) (List.zip as bs)` |
| not-hold premise | `¬ R …` |
| otherwise (`Prior`) | `inductive XPrior : 입력… → Prop` 와 hypothesis `¬ XPrior …` |
| otherwise (`Success`) | `inductive XOk`, constructor `ok : XOk a r → X a r`, `fail : (¬ ∃ r', XOk a r') → X a <otherwise 결과>` |
| otherwise (`unclassified`) | 정의 전체가 `axiom` |
| 함수 파라미터 `def $g` | relation 타입의 인자 `(g : A → B → Prop)` |
| builtin 함수 | `SpecTec.Builtin` 의 함수로 정의한 `def`, 없으면 `opaque` (결과 타입에 값이 있음을 Lean 이 알 때), 아니면 `axiom` |
| extern 함수·relation | `opaque` 또는 `axiom`, 같은 기준 |

relation 쪽 Lean 은 `inductive`, `structure`, `abbrev`, `axiom`/`opaque`, `∀ ∃ ∧ ∨ ¬ =`, `List`, `Option` 과 builtin 의 `def` 만 쓴다.

### 5.2 SL → Lean ITree

본문은 `def Exec.Mod_f {m} [Monad m] (call : ∀ {A}, Exec.Req A → OptionT m A) (입력…) : OptionT m 결과` 이다.

| SL | Lean |
|---|---|
| 블록의 명령들 (차례로 시도되는 대안) | 명령이 하나면 그대로 이어 쓰고, 여럿이면 `a <|> b <|> …` |
| 맞는 대안 없음 | `failure` |
| `If 조건` | `SpecTec.check 조건` (뒤가 이어질 때) 또는 `if … then … else failure` |
| `Case` | `if e matches C _ then … else if … else failure` |
| `Let 패턴 = e` (반박 가능) | `let (패턴) := e \| failure` |
| `Let 패턴 = e` (반박 불가: 변수, 튜플, struct, 경우 하나인 variant) | `let (패턴) := e` |
| 본문 있는 정의 호출 | `let y ← call (Exec.Req.Mod (Exec.Req_Mod.f x))` |
| builtin 호출 | 순수 함수 적용. 부분 함수(리스트 인덱스 등) 는 `SpecTec.ofOption` |
| extern, `axiom` builtin 호출 | 요청. `Exec.handle` 이 host 에게 넘긴다 |
| `Rule` (relation 호출) | `let (출력 패턴) ← call (…) \| failure` |
| `If (D: x) holds, then A else B` | `let o ← SpecTec.attempt (call …)`, `if o.isSome then A else B` |
| not-hold | 같은 `attempt`, 결과가 없어야 `check` 통과 |
| `Otherwise` 블록 | `(본문) <|> (otherwise 블록)` |
| `Result`, `Return` | `pure v` (출력이 여럿이면 튜플) |
| 반복 (요청·부분 연산 없음) | `List.map` over `List.zip`, 앞에 길이 검사 |
| 반복 (요청·부분 연산 있음) | `List.mapM` |
| 반복 조건 | `List.all (List.map …) id` |
| `(패턴)*` 에의 바인딩 | 원소마다 풀어 다시 모은다 |
| 타입 파라미터 | `(K : Type) (beq_K : BEq K)`, 호출하는 쪽은 `inferInstance` |
| 함수 파라미터 | 요청을 만드는 함수 `(g : A → Exec.Req B)`, 부를 때 `call (g a)` |

## 6. 12개 항목에 대한 답

**1. ITree 라이브러리.** 권장안대로 했다. 본문은 `[Monad m]` 과 `call` 에만 기대고 구체적인 트리 타입을 모른다. 연료는 확인용 실행기 `SpecTec.run` (`m := Option`) 에만 있다. 생성 코드는 CRIS 에 의존하지 않는다. CRIS 의 `itreeS` (Lean v4.36.0, Mathlib 필요) 에는 손으로 쓴 묶기 파일로 연결했고, CRIS 본체의 이벤트·실패·모듈 모양에도 맞췄다. 예제와 전체 스펙 모두 컴파일된다 (4절 끝). 연결하려면 본문의 모나드를 `Type → Type _` 로 열어야 했다. 실패를 이벤트의 답 `Option A` 로 실었으므로 `call r := OptionT.mk (trigger (call r))` 이다.

**2. Lean 버전과 패키지.** `leanprover/lean4:v4.36.0`, 외부 패키지 없음 (Mathlib 없음, 표준 라이브러리만). `lake` 프로젝트이고 라이브러리는 `SpecTec` 과 `<Root>` 둘이다. v4.34.0 으로는 이번 출력을 빌드해 보지 않았다. v4.36.0 을 고른 이유는 CRIS 와 같은 버전이기 때문이다.

**3. `extern`/`builtin`.**
- 타입: extern `syntax` 2개는 `opaque T : Type` 이다. 비교가 필요해서 `opaque T.beq : T → T → Bool` 과 `BEq` 인스턴스를 함께 낸다. 이 `beq` 가 실제 같음과 맞는다는 보장은 없다.
- builtin 49개: 12개는 `SpecTec/Builtin.lean` 의 함수로 정의된다 (`sum_nat`, `max_nat`, `rev_`, `concat_`, …). 30개는 `opaque` (결과 타입에 값이 있음을 Lean 이 아는 경우), 7개는 `axiom` 이다 (`Stdlib` 의 집합·맵 연산: `intersect_set`, `union_set`, `unions_set`, `diff_set`, `add_map`, `adds_map`, `update_map`. 결과 타입이 타입 파라미터에 걸려 있다).
- extern 함수·relation 5개: `opaque` 3, `axiom` 2 (`Dynamic#init_objectState`, `EvalCtx#init_archState`).
- relation 쪽 뜻: 타입만 있고 내용은 없다. 이들에 대해서는 아무것도 증명할 수 없다.
- ITree 쪽: extern 5개와 `axiom` builtin 7개는 **요청**이고 `Exec.handle` 이 `host` 인자에게 넘긴다. `host` 의 타입이 `Exec.Req A → OptionT m A` 이므로 host 는 실패할 수 있고, 그 실패는 다른 실패와 똑같이 "이 규칙은 맞지 않는다" 로 다뤄져 `<|>` 가 다음 대안으로 넘어간다. 나머지 builtin 은 순수 함수로 불리므로 실패할 수 없다. 인터프리터가 오류를 내는 입력(`max_nat []`, 음수의 `int_to_nat`) 에는 Lean 이 값을 준다. `opaque` builtin 30개는 컴파일은 되지만 값이 정해져 있지 않다.

**4. 타입의 상호 recursion.** `mutual` 타입 블록은 11개이고 크기(타입 수) 는 49, 34, 15, 10, 9, 7, 5, 4, 4, 3, 2 다. 가장 큰 블록(49개) 은 `Typ/IR.lean` 에 있다. 이 파일의 컴파일은 `deriving BEq` 없이 9.3초, 있으면 39.8초 (최대 3.38GB) 다. 블록만 따로 재지는 않았고 파일 단위 값이다. Lean 이 거부해서 모양을 바꾼 것은 둘이다: `mutual` 안에는 `structure` 를 둘 수 없어 recursion 에 낀 struct 를 constructor 하나인 `inductive` 로 내고, `mutual` 안의 별칭(`abbrev`) 은 쓰이는 자리에 펼친다. `List`/`Option` 안에 recursion 이 있는 nested inductive type 는 그대로 받아들여졌다. 전체 스펙에서 타입 placeholder 는 0개다.

**5. itree 전용 정의의 relation 쪽.** `hint(itree)` 만 있는 정의는 relation 쪽에 선언하지 않는다. `hint(prop)` 정의가 그런 정의를 부르면 Lean 에서 이름을 찾지 못해 빌드가 실패할 텐데, 전체 스펙에서 그런 참조는 0건이다 (빌드 성공으로 확인). 생성기에 이를 미리 잡는 검사는 없다. P1–P3 이 만든 보조 정의는 힌트가 없으므로, 그것을 쓰는 정의들의 대상을 합쳐 물려받는다 (`leangen::targets`).

**6. 두 사본의 이름.** relation 은 스펙 이름 그대로 `Mod.name`, ITree 본문은 `Exec.Mod_name`, 요청은 `Exec.Req_Mod.name` 이다. 처음에는 본문을 `Exec.Mod.name` 으로 했는데, 그 안에서 `Mod.x` 가 `Exec.Mod.x` 로 먼저 풀려 타입 이름과 부딪혔다 (4절 단계 5). 스펙에 `Exec` 라는 모듈이 생기면 이 네임스페이스와 겹친다. 지금은 없다.

**7. 남는 반복.** relation 쪽: `(a, b) ∈ List.zip as bs` 꼴의 `∀` 가 212곳, 길이 등식 `List.length a = List.length b` 가 818곳, 반복 식의 `List.map` 이 386곳이다. 변수 여럿의 반복은 `List.zip` 을 겹쳐 쓰고 (`(a, (b, c)) ∈ List.zip as (List.zip bs cs)`), AL 의 길이 가드는 그대로 길이 등식 hypothesis 로 남는다. ITree 쪽: `List.mapM` 133곳 (요청이나 부분 연산이 든 반복), `List.map` 678곳, 반복 조건 `List.all` 102곳, 반복 패턴에의 바인딩 102곳이다. `zip` 앞에 길이 검사를 두므로 길이가 다르면 잘라 내지 않고 실패한다. `?` 반복은 `Option` 에 대한 같은 꼴이다.

**8. `Prior` 의 가정.** `XPrior` 는 "앞 규칙 중 하나가 이 입력에 맞는다" 를 입력만으로 말하려고, 정의 자신으로 되돌아가는 premise 를 뺀다. 그 premise 가 결론을 낸다고 가정하는 것이다. 생성기는 뺀 premise 가 있는 `Prior` 를 21개 세었고, 그런 constructor 마다 생성된 Lean 에 주석을 단다 (63줄):
`-- assumes that 1 premise(s) leading back to Typing#compat_range conclude`.
`Analysis.negations.assumed` 는 22개라고 `NOTES.md` 에 적혀 있다. 1개의 차이가 어디서 오는지는 확인하지 않았다.

**9. 타입·함수 파라미터.** 타입 파라미터는 양쪽 모두 명시적 인자다. relation 쪽: `inductive Stdlib.ite : ∀ (X : Type), Bool → X → X → X → Prop`. ITree 쪽: `(K : Type) (beq_K : BEq K)` 이고 요청 constructor 도 같은 인자를 가진다 (타입 인자를 받는 요청은 `Sig.lean` 에서 약 48개). 인스턴스를 `[BEq K]` 로 두면 요청을 `match` 로 풀 때 꺼낼 수 없어서 명시적 인자로 했다. 함수 파라미터는 relation 쪽에서 relation 타입 인자 `(V → IR.parameterListIR → Prop)`, ITree 쪽에서 요청을 만드는 함수 `(V → Exec.Req IR.parameterListIR)` 다 (그런 요청은 약 19개). 그래서 요청 타입들은 서로를 가리키고 한 `mutual` 블록에 든다.

**10. `If (D: x) holds`.** `SpecTec.attempt (call …)` 로 한다. `attempt body = OptionT.lift body.run` 이어서 `D` 의 실패가 바깥으로 새지 않고 `Option` 값이 된다. 있으면 `A`, 없으면 `B` 를 고른다. 요청 자체는 `call` 로 한 번 일어난다. 생성된 본문에서 `SpecTec.attempt` 는 46곳이고, SL 의 `if … holds` 명령 수(46) 와 같다.

**11. 요청 뒤의 `failure` 가 `<|>` 로 되돌아가는 곳.** 마지막이 아닌 `<|>` 대안 안에 요청이 있는 곳을 세었다. 그 요청이 부수효과를 냈다면 되돌릴 수 없는 자리다. **정의 80개, 136곳**이고 고치지 않았다. 생성할 때마다 `Spec.fallbacks.tsv` 로 나온다. 많은 순: `Eval#Callee` 10, `Eval#Call` 10, `TypOps#is_defaultable_typeIR` 9, `Eval#Stmt` 5, `EvalCtx#update_var` 4, `Arch#cast_control_plane` 4. 전체 목록은 10절.

**12. 이름 규칙 하나.** 모든 이름은 `Seg { text, index }` 로 들고 `print::ident` 가 한 번에 바꾼다.

| 스펙 | Lean | 규칙 |
|---|---|---|
| `Mod#name` | `Mod.name` | 모듈이 네임스페이스 |
| `t'`, `f''` | `t'`, `f''` | 프라임은 Lean 에서도 식별자 글자 |
| `not-equal` | `not_equal` | 하이픈·공백은 `_` |
| `end`, `at`, `from` | `end_`, … | Lean 키워드 뒤에 `_` |
| constructor `mk`, `rec` | `mk_`, `rec_` | Lean 이 만드는 멤버 이름과 겹치면 `_` |
| 숫자로 시작 | `x14_typing` | 앞에 `x` |
| 기호 | `lbrace_rbrace`, `arrow_colon` | 기호마다 낱말, `_` 로 잇는다 |
| 같은 아톰이 여러 타입에 | `IR.typeIR.TUPLE`, `P4.type.TUPLE` | constructor 는 타입 아래에 있어 부딪히지 않는다 |
| 아톰이 섞인 표기 `% -> % : %` | `arrow_colon` | 아톰을 차례로 이은 것 |
| P1 이 붙인 태그 constructor (`_BASETYPE`) | `Test.type.BASETYPE` | 태그 아톰의 글자 그대로 (타입 이름의 대문자). 아톰이 하나도 없는 경우는 `mk_` |
| 한 범위에서 같은 철자 | `tuple`, `tuple_1` | 뒤의 것에 번호 |
| 생성된 변수 | `c_0`, `h_3`, `a0` | 범위마다 겹치지 않게 번호 |
| 반복 아래 변수 `t` | `ts`, `tss` | 반복 깊이만큼 `s` |

정의 이름을 보고 가르는 특별 처리는 없다.

## 7. `al-lean-gen` 에서 가져온 것과 버린 것

가져온 것 (필요한 코드만 옮기고 새 AST 에 맞게 다시 썼다):

- 이름 짓기와 범위별 번호 매기기 (`name.rs`), 정의 조회표 (`table.rs`), SCC 순서 (`order.rs`).
- 타입 번역과 `mutual` 안에서 struct·별칭을 다루는 방법 (`typ.rs`).
- 바인딩 premise 를 패턴으로 되돌리기 (`inline.rs`).
- 규칙 = constructor, 함수 호출 = 새 변수 + hypothesis 라는 relation 번역의 뼈대.
- 알게 된 것: 큰 `mutual` 이 느리다는 것, `Typing#Expr` 묶음이 가장 크다는 것, 변수끼리의 등식은 대입하지 않는다는 것.

버린 것:

- 실패 relation `X_fail`, `X_fail_k`, `X_nofire` 와 그것을 만들던 pass 4 의존. otherwise 와 not-hold 는 `¬` 로 쓴다.
- 문자열을 바로 찍는 출력. Lean AST 를 거친다.
- 한 파일 출력과 `scripts/leangen-check.py`. 여러 파일의 `lake` 프로젝트로 바꾸었다.
- Lean v4.34.0. v4.36.0 으로 바꾸었다.
- 블록을 통째로 `axiom` 으로 바꿔 다시 돌리는 반복 절차. `--axiomatize` 옵션은 남겼지만 전체 스펙에 쓸 일이 없었다.

## 8. 직접 정한 것과 이유

| 정한 것 | 이유 |
|---|---|
| 힌트 없는 생성 정의(P1–P3 의 보조) 는 쓰는 쪽의 대상을 물려받는다 | P3 뒤에 `hint::collect` 를 다시 돌리면 힌트 없는 보조 정의에서 거부된다. pass 와 스펙을 고치지 않고 생성기에서 풀었다 |
| 요청 타입을 모듈별 묶음으로 나눈 두 층 | Lean 이 constructor 수백 개가 넘는 타입을 실행 코드로 못 만든다. 묶음 크기 128 은 여유를 둔 값이다 |
| 본문 이름 `Exec.Mod_name` | 6절 항목 6 |
| 모든 타입에 `deriving BEq` | 본문이 값을 비교한다. 비용은 타입 파일 컴파일 시간 (4절 단계 3) |
| 본문은 평평한 `do` 블록 | `match` 를 겹치면 Lean 이 "남는 대안" 오류를 낸다. 모양 검사는 `matches`, 바인딩은 `let … \| failure` |
| 반박 불가 패턴은 `\| failure` 없이 | 있으면 Lean 이 도달할 수 없는 대안이라고 거부한다 |
| `axiom` builtin 은 ITree 에서 host 요청 | `axiom` 은 실행 코드가 없다. `noncomputable` 로 두면 본문 전체가 실행 불가가 된다 |
| 실행기 `run` 의 결과는 `Option (Option α)` | 바깥은 연료, 안은 실패. 둘을 섞지 않는다 |
| stuck 은 `SpecTec.enter` 에만 | 생성된 정의에는 stuck 도 `ub` 비트도 없다. 실패는 그냥 `failure` 다 |
| 생성기 커밋 중 ITree 쪽은 한 커밋 | 요청·본문·tie 가 따로는 빌드되지 않는다 |
| 생성된 보조 정의의 파일은 그것을 쓰는 정의들의 파일 중 경로 순으로 첫째 | 해시 순서에 맡기면 실행마다 파일 배치가 달라졌다 |

## 9. 검증한 것, 안 된 것, 확인 못 한 것

돌려서 확인한 것:

- `make test`: 71개 모두 통과 (환경변수 없이). 마지막 커밋 뒤에 다시 돌렸다. 스냅샷·테스트·제외 목록은 건드리지 않았다.
- `make fmt-check`: 통과. `make lint`: 종료 코드 0, `leangen/` 과 `cli/` 의 새 코드에는 경고가 없다 (남은 경고는 생성된 파서 코드 32건과 기존 파일 8건).
- pass 를 고치지 않았으므로 `NOTES.md` 의 k=1..3 `run`/`sim` 재검증은 하지 않았다.
- `spec/` 은 고치지 않았다 (힌트도).
- 전체 스펙 `lake build` 성공, `sorry` 0, `axiom` 10.
- 예제: `check.sh` 가 "all cases agree" 로 끝난다.
- 예제의 증명: `examples/lean/mini/cris/check.sh /root/leangen-retry/cris-try` 가 "all trees agree", "all proofs check" 로 끝난다 (벽시계 약 4초, 이미 빌드된 상태에서).
- 두 번째 예제의 soundness 증명: `examples/lean/loop/cris/check.sh /root/leangen-retry/cris-try` 가 "all proofs check" 로 끝난다 (약 3초, 이미 빌드된 상태에서). 생성기를 고치지 않았으므로 `make test`, `make fmt-check`, `make lint` 는 다시 돌리지 않았다.
- 전체 스펙: `examples/lean/spec-proof/check.sh /root/leangen-retry/cris-try /root/leangen-retry/spec-lean` 이 "all proofs check, except main_soundness, which is stated with sorry" 로 끝난다 (처음부터 빌드하면 약 1분 10초). `sweep.sh` 는 1분 13초에 303개로 멈춘다. `sweep.sh … HostAnswers` 는 307개.

안 했거나 확인 못 한 것:

- **전체 스펙 ITree 는 host 가 필요 없는 요청 5개만 실행해 봤다** (4절 끝). P4 프로그램을 넣어 돌린 적은 없다. 그러려면 extern 5개와 builtin 요청 7개에 답하는 host 가 있어야 하고, `opaque` builtin 30개는 값이 정해져 있지 않다. 인터프리터와 비교한 것은 예제 16개 입력뿐이다.
- **relation 과 ITree 가 같은 뜻이라는 증명은 예제의 정의 4개 (`is_numeric`, `Type_eq`, `width`, `Cast`) 에 대해서만 있다** (4절 끝 "첫 증명"). 전체 스펙에 대해서는 없다. 최상위 진입점 `enter` 는 뼈대이고 soundness 증명은 없다.
- CRIS 는 이벤트·실패·`LMod` 모양까지 맞췄다 (4절 끝). 시뮬레이션 증명 (`wsim`) 은 써 보지 않았다. 본문이 실패 뒤에 다음 규칙으로 넘어가는 것 (`OptionT`) 이 기존 포팅의 되돌릴 수 없는 UB/NB 와 다르고, 이것이 증명에서 어떤 부담인지 모른다.
- 작은 fixture 들에 대해 따로 돌려 보지 않았다. 확인한 입력은 `leanprep-mini.spectec`, `examples/lean/loop/Loop.spectec`, `spec/` 셋이다.
- `Prior` 의 가정 (21개) 과 `Success` 형태가 원래 스펙과 같은 뜻인지는 leanprep 의 분석을 믿은 것이고 Lean 에서 확인하지 않았다.
- extern 타입의 `beq` 는 `opaque` 다.
- 요청 뒤 실패가 되돌아가는 136곳 (항목 11) 은 세기만 했다.
- 타입 파일의 `deriving BEq` 비용을 줄이는 일 (예: 필요한 타입에만) 은 하지 않았다.

## 10. 항목 11 의 전체 목록 (정의, 곳 수)

`Stdlib#strip_prefix_rec` 1, `Stdlib#strip_suffix_rec` 1, `TypOps#unroll_typeIR` 1, `TypOps#is_defaultable_typeIR` 9, `TypOps#optional_annotation_of_parameterIR''` 1, `TypOps#Type_alpha` 1, `ValOps#nat_of_integerValue` 1, `ValOps#write_bits_from_value` 1, `ValOps#bin_satplus` 1, `ValOps#bin_satminus` 1, `ValOps#cast_to_enum'` 1, `ValOps#cast_tuple` 1, `ValOps#cast_enum` 1, `ValOps#cast_record_field` 1, `Overload#match_overloaded_named` 2, `Overload#match_overloaded_unnamed` 3, `Overload#find_overloadeds_named` 1, `Overload#find_overloadeds_unnamed` 1, `Overload#find_overloaded` 3, `Overload#find_non_overloaded` 1, `Anno#name_annotation_opt` 1, `Anno#name_annotation_default` 1, `Anno#qualify_objectId` 1, `IROps#lift_typeIR` 1, `IROps#lift_typeDefIR_as_typeName` 1, `IROps#lift_castExpressionIR` 1, `IROps#lift_callableTargetIR_as_expression` 1, `IROps#lift_callExpressionIR` 1, `IROps#lift_tupleKeysetExpressionIR` 1, `IROps#lift_statementIR` 1, `IROps#lift_callableTargetIR_as_lvalue` 1, `IROps#lift_directApplicationStatementIR` 1, `IROps#lift_instantiationIR` 3, `IROps#lift_tableEntryIR` 1, `IROps#lift_declarationIR` 1, `Cast#Impl_neq` 1, `Cast#cast_unary` 1, `InstCtx#find_callableDef_non_overload` 3, `Inst#Expr` 3, `Inst#Stmt` 1, `Inst#InstDecl` 1, `Inst#Decl` 1, `Inst#Constructor` 2, `Inst#init_tableKeys` 1, `Inst#init_tableEntries` 1, `EvalCtx#update_var` 4, `EvalCtx#find_callableDef_overloaded` 3, `EvalCtx#is_table_named` 1, `EvalCtx#find_table_qualified` 1, `EvalCtx#find_table_ids` 2, `EvalCtx#find_table_unqualified` 1, `EvalCtx#find_objectState` 1, `EvalCtx#update_objectState` 1, `Eval#Expr` 3, `Eval#Stmt` 5, `Eval#Callee` 10, `Eval#Copy_in_arg` 1, `Eval#Copy_in_optional` 1, `Eval#Call` 10, `Eval#match_keysets` 2, `Eval#Eval_keyset_simple` 1, `Eval#ForInitStmt` 1, `Eval#ForInitStmts` 1, `Eval#ForThreeClauseStmt` 2, `Eval#values_of_setValue` 2, `Eval#ForInStmt` 1, `Eval#SwitchCases_table` 1, `Eval#SwitchCases_general` 1, `Eval#SelectCase_match` 1, `Eval#TableMatch` 1, `Eval#largest_priority_wins` 1, `Arch#cast_control_plane` 4, `Arch#find_tableActionIR_qualified` 1, `Arch#find_tableActionIR_unqualified'` 1, `Arch#TableObject_create_entry_action` 1, `Arch#TableObject_add_entry` 1, `V1model#field_list_annotation_index` 1, `V1model#field_list_annotation_index'` 1, `V1model#fields_with_field_list_index` 1, `V1model#field_has_field_list_index` 1
