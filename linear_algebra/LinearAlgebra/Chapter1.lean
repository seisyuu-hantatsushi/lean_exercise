import Mathlib

set_option linter.style.header false

/-
 Kを体, VをK上の線形空間とする
-/

variable (K : Type*) {V : Type*}
variable [Field K]
variable [AddCommGroup V]
variable [Module K V] 

-- nは自然数
variable {n : ℕ}

-- 定義1.2.1は体の定義

-- 定義1.2.2 xが基底であることの定義
def definition_1_2_2 (x : Fin n → V) : Prop :=
  ∀v : V, ∃! a: Fin n → K, v = ∑ i, a i • x i

alias basis := definition_1_2_2

-- 命題 1.2.3
theorem proposition_1_2_3 (x : Fin n → V) :
  let f := fun a : Fin n → K => ∑ i, a i • x i -- 写像 f: K^n -> V
  let P := basis K x
  let Q := Function.Bijective f
  let R := (∀ v : V, ∃ a : Fin n → K, f a = v) ∧
    (∀ b : Fin n → K, f b = 0 → ∀ i, b i = 0)
  (P ↔ Q) ∧ (Q ↔ R) := by
  intro f P Q R
  constructor
  · change (∀ v : V, ∃! a, v = f a) ↔ Function.Bijective f
    simpa only [eq_comm] using (Function.bijective_iff_existsUnique f).symm
  · constructor
    · rintro ⟨hi, hs⟩
      refine ⟨hs, ?_⟩
      intro b hb i
      have h0 : f 0 = 0 := by simp [f]
      have heq : b = 0 := hi (hb.trans h0.symm)
      exact congrFun heq i
    · rintro ⟨hs, hzero⟩
      refine ⟨?_, hs⟩
      intro a b hab
      have hdiff : f (a - b) = 0 := calc
        f (a - b) = f a - f b := by simp only [f, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
        _ = 0 := sub_eq_zero.mpr hab
      funext i
      exact sub_eq_zero.mp (hzero (a - b) hdiff i)
