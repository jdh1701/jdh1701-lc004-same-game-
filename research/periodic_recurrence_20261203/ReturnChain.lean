import Mathlib

/-! The algebraic step of the shorter stabilization proof.
A return chain of length h consists of h complete modified blocks
followed by one modified prefix. Each prefix syllable may be inverted.
The reduction from game words to independent signed syllables is on paper. -/
namespace LC004.ReturnChain
variable {G : Type*} [Group G]

inductive Variant : List G → G → Prop where
  | nil : Variant [] 1
  | keep {l x} (g : G) : Variant l x → Variant (g :: l) (g*x)
  | flip {l x} (g : G) : Variant l x → Variant (g :: l) (g⁻¹*x)

theorem original (l : List G) : Variant l l.prod := by
  induction l with
  | nil => exact Variant.nil
  | cons g _ ih => exact Variant.keep g ih

inductive Chain (l : List G) : Nat → G → Prop where
  | last {x} : Variant l x → Chain l 0 x
  | step {x y k} : Variant l x → Chain l k y → Chain l (k+1) (x*l.prod⁻¹*y)

/-- Extend every prefix by g. The new inverse suffix cancels the next g,
so only the first choice survives. -/
theorem prepend {l : List G} {k : Nat} {y : G} (h : Chain l k y) (g : G) :
    Chain (g :: l) k (g*y) ∧ Chain (g :: l) k (g⁻¹*y) := by
  induction h with
  | last v => exact ⟨Chain.last (Variant.keep g v), Chain.last (Variant.flip g v)⟩
  | @step x y k v _ ih =>
    constructor
    · have h1 := Chain.step (Variant.keep g v) ih.1
      simpa only [List.prod_cons, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h1
    · have h1 := Chain.step (Variant.flip g v) ih.1
      simpa only [List.prod_cons, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h1

theorem close (l : List G) (h : ∀ g ∈ l, g*g*g = 1) : Chain l l.length 1 := by
  induction l with
  | nil => exact Chain.last Variant.nil
  | cons g t ih =>
    have hg := h g (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have step := Chain.step (Variant.flip g (original t)) (prepend ht g).2
    have e : (g⁻¹ * t.prod) * (g :: t).prod⁻¹ * (g⁻¹ * 1) = 1 := by
      calc
        _ = (g * g * g)⁻¹ := by rw [List.prod_cons]; group
        _ = 1 := by rw [hg, inv_one]
    rw [e] at step
    exact step

#print axioms close
end LC004.ReturnChain
