/-
The bodies of the definitions of `hand.txt` keep the contracts written
for them in `Contract.lean`. Written by hand.
-/
import SpecProof.P4.Post

namespace SpecProof.P4

open SpecProof

/--
Closes a branch of a body against a contract about kinds: at a result,
the kind is read off; at a failure, the kind assumed of the input does
not fit the shape the branch has found.
-/
macro "kind_close" : tactic =>
  `(tactic| (
      intros
      try simp only [contract] at *
      all_goals (intros; (try injections); (try subst_vars))
      all_goals first
        | (simp_all [contract, kindOf]; done)
        | (unfold kindOf at *; (repeat' split at *) <;> first
            | (simp_all [contract, kindOf]; done)
            | (subst_vars; simp_all [contract, kindOf]; done)
            | (subst_vars; grind))))

theorem keeps_ValOps_un_lnot : ∀ value,
    Holds HostOk Post (Exec.ValOps_un_lnot (m := M) call value) (post_ValOps_un_lnot value) := by
  intro value
  unfold Exec.ValOps_un_lnot post_ValOps_un_lnot
  total_steps
  all_goals kind_close

theorem keeps_ValOps_un_plus : ∀ value,
    Holds HostOk Post (Exec.ValOps_un_plus (m := M) call value) (post_ValOps_un_plus value) := by
  intro value
  unfold Exec.ValOps_un_plus post_ValOps_un_plus
  total_steps
  all_goals kind_close

theorem keeps_ValOps_un_minus : ∀ value,
    Holds HostOk Post (Exec.ValOps_un_minus (m := M) call value) (post_ValOps_un_minus value) := by
  intro value
  unfold Exec.ValOps_un_minus post_ValOps_un_minus
  total_steps
  all_goals kind_close

theorem keeps_ValOps_un_bnot : ∀ value,
    Holds HostOk Post (Exec.ValOps_un_bnot (m := M) call value) (post_ValOps_un_bnot value) := by
  intro value
  unfold Exec.ValOps_un_bnot post_ValOps_un_bnot
  total_steps
  all_goals kind_close

theorem keeps_ValOps_un_op : ∀ unop value,
    Holds HostOk Post (Exec.ValOps_un_op (m := M) call unop value) (post_ValOps_un_op unop value) := by
  intro unop value
  unfold Exec.ValOps_un_op post_ValOps_un_op
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_plus : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_plus (m := M) call value_l value_r)
      (post_ValOps_bin_plus value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_plus post_ValOps_bin_plus
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_minus : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_minus (m := M) call value_l value_r)
      (post_ValOps_bin_minus value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_minus post_ValOps_bin_minus
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_mul : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_mul (m := M) call value_l value_r)
      (post_ValOps_bin_mul value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_mul post_ValOps_bin_mul
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_satplus : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_satplus (m := M) call value_l value_r)
      (post_ValOps_bin_satplus value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_satplus post_ValOps_bin_satplus
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_satminus : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_satminus (m := M) call value_l value_r)
      (post_ValOps_bin_satminus value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_satminus post_ValOps_bin_satminus
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_band : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_band (m := M) call value_l value_r)
      (post_ValOps_bin_band value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_band post_ValOps_bin_band
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_bxor : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_bxor (m := M) call value_l value_r)
      (post_ValOps_bin_bxor value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_bxor post_ValOps_bin_bxor
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_bor : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_bor (m := M) call value_l value_r)
      (post_ValOps_bin_bor value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_bor post_ValOps_bin_bor
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_le : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_le (m := M) call value_l value_r)
      (post_ValOps_bin_le value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_le post_ValOps_bin_le
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_ge : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_ge (m := M) call value_l value_r)
      (post_ValOps_bin_ge value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_ge post_ValOps_bin_ge
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_lt : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_lt (m := M) call value_l value_r)
      (post_ValOps_bin_lt value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_lt post_ValOps_bin_lt
  total_steps
  all_goals kind_close

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem keeps_ValOps_bin_gt : ∀ value_l value_r,
    Holds HostOk Post (Exec.ValOps_bin_gt (m := M) call value_l value_r)
      (post_ValOps_bin_gt value_l value_r) := by
  intro value_l value_r
  unfold Exec.ValOps_bin_gt post_ValOps_bin_gt
  total_steps
  all_goals kind_close

end SpecProof.P4
