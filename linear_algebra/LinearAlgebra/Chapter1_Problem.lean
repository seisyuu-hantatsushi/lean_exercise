import LinearAlgebra.Chapter1

set_option linter.style.header false

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V]
variable [Module K V]

example : ∀ x : V, x + x = x → x = 0 := by
  intro x h
  have h': x + x = x + 0 := h.trans (add_zero x).symm
  exact add_left_cancel h'

example : ∀ x : V, (0 : K) • x = 0 := by
  intro x
  have h : (0 : K) • x + (0 : K) • x = (0 : K) • x := 
 
