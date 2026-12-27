# Lean 생성 전 pass 기록

브랜치 `leanprep` (base `origin/main` = `9729b1f1d`). 로컬 커밋만 있고 push 하지 않았다. Lean 출력은 없다. `spec/` 은 힌트를 달았고, 인스턴스화가 타입 검사가 끝난 프로그램을 받도록 고쳤다 (아래 "스펙에 한 일"). 그에 따라 스펙과 호출 경로를 찍는 스냅샷 10개를 갱신했다. exclude 목록은 손대지 않았다.

## 구성

```
EL → IL → AL ─ P0, P4 (읽기만) ─ P1~P3 (고침) → AL ─┬─ Lean 관계
                                                   └─ SL (기존 변환) → Lean ITree
```

| pass | 파일 | 하는 일 | 상태 |
|---|---|---|---|
| P0 | `leanprep/hint.rs` | 정의마다 `hint(prop)` / `hint(itree)` / `hint(entry)` 를 읽고 검사한다 | 새로 구현 |
| P1 | `leanprep/ctor/` | 이름표 없는 타입 포함에 생성자를 넣는다 | 이전 브랜치에서 가져옴 |
| P2 | `leanprep/flatten.rs` | 식 안의 함수 호출을 전제로 꺼낸다 | 이전 브랜치에서 가져옴 |
| P3 | `leanprep/unroll.rs` | 호출이 든 반복 전제를 nil/cons 도우미로 바꾼다 | 가져옴 + 힌트 물려주기 |
| P4 | `leanprep/prop/otherwise.rs` | `hint(prop)` 정의의 otherwise 를 분류한다 | 새로 구현 |
| P5 | `pass/structure` | AL→SL. 기존 변환을 그대로 쓴다 | 손대지 않음 |

- 실패 전파는 pass 가 아니다. Lean 을 찍을 때 ITree 위에 옵션 모나드를 얹어 처리하기로 했다. 그래서 옵션으로 올리는 pass 와, 실패 이유를 규칙으로 나열하던 예전 pass 4 (`fail.rs`) 는 이 브랜치에 없다.
- P0, P4 는 스펙을 고치지 않고 값을 돌려준다 (`leanprep::analyze`). 그 값을 쓰는 쪽은 Lean 생성기다.
- P4 는 P1~P3 을 적용하기 **전의** AL 을 읽는다. P3 이 반복 전제가 요구하는 결과(`: OK`)를 도우미 안으로 옮기기 때문에, 그 뒤에 읽으면 요구하는 결과가 안 보인다. otherwise 가 있는 정의의 집합은 P1~P3 앞뒤가 같으므로 분류 결과는 그대로 쓸 수 있다.

## 스펙에 한 일

- **힌트**: 규칙이 있는 모든 정의에 `hint(prop)`, `hint(itree)`, 또는 둘 다를 달았다. 줄 번호가 밀리지 않게 기존 줄 끝에 붙였다.
- **`Inst#Program` 이 `p4programIR` 을 받는다**: 전에는 인스턴스화 규칙이 `Typing#Program` 을 직접 불러서, itree 인 `Inst#Program` 때문에 타이핑 전체에 itree 가 붙었다. 이제 타입 검사를 부르지 않는다. `Arch#Program_init`, `V1model#Init`, `Ebpf#Init`, `Psa#Init` 도 `p4programIR` 을 받는다.
- **`mod Entry`** (`spec/26-entry/1-entry.spectec`): 소스 `p4program` 을 받아 타입 검사를 하고 넘기는 진입 관계 5개다 (`Typing`, `Inst`, `V1model`, `Ebpf`, `Psa`). 명령줄, 테스트, 시뮬레이터가 이것을 부른다. `hint(entry)` 를 달았다. P0 은 이 힌트가 있는 정의를 어느 대상으로도 내지 않고, 다른 정의가 참조하면 오류를 낸다.
- **효과**: 둘 다 달린 정의가 690개에서 357개로 줄었다. prop 만 335, itree 만 325. 타이핑 폴더(10~14) 274개 가운데 itree 도 붙은 것은 17개다.

## 실행 방법

```bash
make build
```

첫 k개 고치는 pass(P1~P3) 적용은 환경변수로 한다. 없으면 0 (기존 동작).

```bash
P4SPECTEC_AL_PASSES=3 ./p4spectec/target/release/p4spectec algo spec > al3.txt
```

P0, P4 의 결과와 불변식 수를 stderr 로 본다.

```bash
P4SPECTEC_AL_CHECK=1 P4SPECTEC_AL_PASSES=3 ./p4spectec/target/release/p4spectec algo spec > /dev/null
```

힌트를 다시 단다 (기존 힌트를 지우고 새로 쓴다).

```bash
python3 scripts/leanprep-hints.py
```

## 확인한 것

### 기본 동작 (pass 끔)

`make test` 71개 전부 통과. 힌트만 단 시점에는 기존 스냅샷 그대로 통과했고, `Entry` 를 만들면서 스냅샷 10개(`speclang` 8, `sim/neg` 2)를 갱신했다.

### 고치는 pass (전체 스펙)

| k | pass | 불변식 (pass 앞 → 뒤) | `test-run-al` | `test-sim-al` | case별 비교 (4477건) |
|---|---|---|---|---|---|
| 0 | 없음 | cast 7679, 중첩 호출 1050, 호출이 든 반복 전제 298 | 6/6 | 9/9 | 기준 |
| 1 | P1 | cast 7679 → **0** | 6/6 | 9/9 | 같음 4477 / 다름 0 |
| 2 | P1~P2 | 중첩 호출 → **0** (꺼낸 호출 1260) | **5/6** | 9/9 | 같음 4477 / 다름 0 |
| 3 | P1~P3 | 호출이 든 반복 전제 → **0** (도우미 관계 90, 함수 309) | **5/6** | 9/9 | 같음 4477 / 다름 0 |

- 통과하지 않은 것: k≥2 에서 `run` 스위트의 `fixture_neg_al` 스냅샷 테스트 1개가 실패한다. P2 가 호출을 전제로 꺼내면서 실패 메시지의 추적 경로가 달라지기 때문이다. 스냅샷은 갱신하지 않았다.

- "같음"은 `logs/*-al.log` 의 case별 상태(pass/fail/exclude)가 k=0 과 같다는 뜻이다 (`scripts/leanprep-compare.py`).
- k=3 의 AL 을 기존 AL→SL 변환이 받는다 (`struct spec` 종료 코드 0).

### P0 (힌트 검사)

| 입력 | 결과 |
|---|---|
| `scripts/leanprep-mini.spectec` | 통과. prop 7, itree 5, 둘 다 5 |
| 같은 파일에서 힌트를 모두 뺀 것 | 오류 7건 (`… has neither hint(prop) nor hint(itree)`) |
| 같은 파일에서 `$is_numeric` 을 itree 만으로 바꾼 것 | 오류 2건 (`… has hint(prop) but refers to Test#is_numeric, which lacks it`) |
| 전체 스펙 | 통과. prop 692, itree 682, 둘 다 357 |

- 힌트가 필요한 것은 규칙이 있는 정의다: 정의된 relation, 정의된 dec, 표(tbl) dec. `extern` 과 `builtin` 은 힌트 없이 양쪽에서 쓸 수 있다.
- P3 이 만든 도우미는 자기를 만든 정의의 힌트를 물려받는다.

### P4 (otherwise 분류)

| 입력 | 그대로 (`Prior`) | 나누기 (`Success`) | 분류 못 함 |
|---|---|---|---|
| 예제 | `$is_numeric` | `Cast_neq` | 없음 |
| 전체 스펙, 지금 힌트 (prop 정의만) | 55 | 2 (`Expl_neq`, `Impl_neq`) | 1 (`$find_name_annotation_opt`) |
| 전체 스펙, 모든 정의를 prop 으로 본 임시 복사본 | 70 | 3 (위 둘 + `$cast_control_plane`) | 1 (같음) |

- 셋째 줄은 손으로 가른 수(otherwise 74곳: 그대로 70, 나누기 3, 오류 1)와 같다. 불성립 전제가 자기 정의로 되돌아오는 곳은 없다.
- 결과에서 재귀하거나 결과를 검사하지 않고 넘기는 정의는 22개다 (`assumed`). `Prior` 는 이 정의들이 입력 모양이 맞으면 결과를 낸다고 가정한다.

## 한계와 안 한 것

- **힌트는 스크립트가 단 첫 판이다.** 폴더 10~14 를 prop, 15~25 를 itree 로 시작하고, P0 이 어긋난다고 알리는 참조마다 빠진 힌트를 더했다. 어디서도 안 닿는 정의는 둘 다 달았다. 둘 다 357개 가운데 167개가 이렇게 붙은 것이고 그중 152개가 `08-irops` 다. 정말 안 쓰이는 정의인지는 확인하지 않았다.
- **P4 의 판정은 한 규칙 안만 본다.** 되돌아오는 호출의 결과가 그 규칙 안에서 무엇과 맞춰지는지(`matches`, 같음 검사, 구조 분해)를 otherwise 의 결과와 견준다. 다른 정의를 거쳐 흘러간 결과는 따라가지 않는다. 견줄 수 없는 모양은 "겹칠 수 있다"로 본다.
- **성공판 나누기는 하지 않는다.** P4 는 "나눠야 한다"까지만 정한다. 나눈 결과에는 "성공판이 어떤 결과도 내지 않는다"는 부정이 들어가는데 AL 에 그 문법이 없다.
- **예제 스펙은 실행해 보지 않았다.** `run` 명령은 P4 프로그램을 진입 관계의 입력으로 넘기는데 예제의 `Main` 은 입력이 없다. 예제는 `algo`, `struct` 출력과 P0/P4 결과만 확인했다.
- **중간 커밋 하나에 경고가 있다.** P0 커밋에서는 `util/graph.rs` 의 `graph`, `reaches` 를 아직 아무도 안 쓴다 (P4 커밋에서 쓴다).
- 옵션 모나드로 찍은 Lean 이 SL 인터프리터와 같은 뜻인지는 여기서 확인할 수 없다. Lean 생성기 쪽 일이다.
