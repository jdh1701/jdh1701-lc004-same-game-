import LC004.FusionStack

/-! A decidable maximal-run test for short words, and a projection principle.
The Boolean recursion uses the proved fusion correspondence. All numerical
examples are reduced by the kernel. -/
namespace LC004.PeriodicRepair

variable {q r : Nat}

/-- Map every color consistently to one new color or drop it altogether. -/
theorem project_erases (f : Fin q → Option (Fin r)) {u v : List (Fin q)}
    (h : Erases u v) : Erases (u.filterMap f) (v.filterMap f) := by
  induction h with
  | refl _ => exact Erases.refl _
  | next step _ ih =>
    cases step with
    | pair l t a =>
      cases ha : f a with
      | none => simpa [List.filterMap_append, ha] using ih
      | some b =>
        rw [List.filterMap_append] at ih
        simpa [List.filterMap_append, ha] using
          (Erases.next (SmallErase.pair (l.filterMap f) (t.filterMap f) b) ih)
    | triple l t a =>
      cases ha : f a with
      | none => simpa [List.filterMap_append, ha] using ih
      | some b =>
        rw [List.filterMap_append] at ih
        simpa [List.filterMap_append, ha] using
          (Erases.next (SmallErase.triple (l.filterMap f) (t.filterMap f) b) ih)

/-- Arbitrary whole-color projections preserve winning, even with identification. -/
theorem project_win (f : Fin q → Option (Fin r)) {w : List (Fin q)}
    (hw : RawMaxErases w []) : RawMaxErases (w.filterMap f) [] :=
  aux_erases_to_raw_max_win (project_erases f (raw_max_win_to_aux_erases hw))

def accepts : List (Fin q) → List (Fin q) → Bool
  | [], s => s.isEmpty
  | a :: w, s =>
      if s.head? = some a then accepts w s.tail || accepts w s
      else accepts w (a :: s)

theorem accepts_iff (w s : List (Fin q)) :
    accepts w s = true ↔ FusionEval s w [] := by
  induction w generalizing s with
  | nil =>
    constructor
    · intro h
      cases s with
      | nil => exact FusionEval.done []
      | cons _ _ => simp [accepts] at h
    · intro h
      cases h
      rfl
  | cons a w ih =>
    rw [accepts]
    by_cases h : s.head? = some a
    · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h
      rw [if_pos h, Bool.or_eq_true, ih, ih]
      constructor
      · rintro (hp | hs)
        · exact FusionEval.pop a hp
        · exact FusionEval.stay a hs
      · intro he
        cases he with
        | push _ hn _ => exact (hn rfl).elim
        | pop _ he => exact Or.inl he
        | stay _ he => exact Or.inr he
    · rw [if_neg h, ih]
      constructor
      · exact FusionEval.push a h
      · intro he
        cases he with
        | push _ _ he => exact he
        | pop _ _ => exact (h rfl).elim
        | stay _ _ => exact (h rfl).elim

theorem win_iff (w : List (Fin q)) :
    RawMaxErases w [] ↔ accepts w [] = true :=
  (raw_max_win_iff_fusionEval w).trans (accepts_iff w []).symm

def copies (w : List (Fin q)) : Nat → List (Fin q)
  | 0 => []
  | k+1 => w ++ copies w k

def seed : List (Fin 3) := [0,1,0,1,1,2,1,0,2,0,1,1,0,2,2]

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem seed_loses : ¬ RawMaxErases seed [] := by
  rw [win_iff]
  decide +kernel

theorem square_loses : ¬ RawMaxErases (copies seed 2) [] := by
  rw [win_iff]
  decide +kernel

theorem cube_loses : ¬ RawMaxErases (copies seed 3) [] := by
  rw [win_iff]
  decide +kernel

/-- A short exact test for the absence of any one-letter repair. -/
theorem no_single_deletion (i : Fin 15) :
    ¬ RawMaxErases (seed.eraseIdx i.val) [] := by
  rw [win_iff]
  revert i
  decide +kernel


/-- A bit prescribes a pop (zero) or stay (one) at each matched letter. -/
def guided : List (Fin q) → List (Fin q) → Nat → Bool
  | [], s, _ => s.isEmpty
  | a :: w, s, k =>
    if s.head? = some a then
      if k % 2 = 0 then guided w s.tail (k / 2) else guided w s (k / 2)
    else guided w (a :: s) k

theorem guided_sound (w s : List (Fin q)) (k : Nat)
    (h : guided w s k = true) : FusionEval s w [] := by
  induction w generalizing s k with
  | nil =>
    cases s with
    | nil => exact FusionEval.done []
    | cons _ _ => simp [guided] at h
  | cons a w ih =>
    rw [guided] at h
    by_cases e : s.head? = some a
    · rw [if_pos e] at h
      obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp e
      split at h
      · exact FusionEval.pop a (ih _ _ h)
      · exact FusionEval.stay a (ih _ _ h)
    · rw [if_neg e] at h
      exact FusionEval.push a e (ih _ _ h)

theorem guided_win (w : List (Fin q)) (k : Nat) (h : guided w [] k = true) :
    RawMaxErases w [] :=
  (raw_max_win_iff_fusionEval w).mpr (guided_sound w [] k h)

theorem power4_wins : RawMaxErases (copies seed 4) [] := by
  apply guided_win _ 2148566019
  decide +kernel

theorem power6_wins : RawMaxErases (copies seed 6) [] := by
  apply guided_win _ 567485913400323
  decide +kernel

theorem power7_wins : RawMaxErases (copies seed 7) [] := by
  apply guided_win _ 580602806961155
  decide +kernel

theorem power9_wins : RawMaxErases (copies seed 9) [] := by
  apply guided_win _ 1199616549853072491523
  decide +kernel

theorem copies_add (w : List (Fin q)) (m n : Nat) :
    copies w (m+n) = copies w m ++ copies w n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add, copies, ih, copies, List.append_assoc]

theorem win_add (w : List (Fin q)) {m n : Nat}
    (hm : RawMaxErases (copies w m) []) (hn : RawMaxErases (copies w n) []) :
    RawMaxErases (copies w (m+n)) [] := by
  rw [copies_add, raw_max_win_iff_fusionEval]
  exact fusionEval_append ((raw_max_win_iff_fusionEval _).mp hm)
    ((raw_max_win_iff_fusionEval _).mp hn)

theorem all_from_six (n : Nat) (hn : 6 ≤ n) :
    RawMaxErases (copies seed n) [] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h10 : n < 10
    · interval_cases n
      · exact power6_wins
      · exact power7_wins
      · exact win_add seed power4_wins power4_wins
      · exact power9_wins
    · have hh := win_add seed (ih (n-4) (by omega) (by omega)) power4_wins
      rwa [Nat.sub_add_cancel (by omega : 4 ≤ n)] at hh

theorem active_square_counterexample :
    ∃ w : List (Fin 3), (∃ k : Nat, 0 < k ∧ RawMaxErases (copies w k) []) ∧
      ¬ RawMaxErases (copies w 2) [] :=
  ⟨seed, ⟨4, by decide, power4_wins⟩, square_loses⟩

#print axioms project_win
#print axioms active_square_counterexample
#print axioms all_from_six
#print axioms no_single_deletion
#print axioms cube_loses

/-- Upper bound on the number of old stack cells that can be removed. -/
theorem enough_input {s w t : List (Fin q)} (h : FusionEval s w t) :
    s.length ≤ w.length + t.length := by
  induction h with
  | done _ => simp
  | push _ _ _ ih => simp only [List.length_cons] at *; omega
  | pop _ _ ih => simp only [List.length_cons] at *; omega
  | stay _ _ ih => simp only [List.length_cons] at *; omega

/-- The slack is input length minus stack height. A push spends two
units, a stay one and a pop none. Only completeness is needed for rejection. -/
def possible : List (Fin q) → List (Fin q) → Nat → Bool
  | [], _, _ => true
  | a :: w, s, b =>
    if s.head? = some a then
      possible w s.tail b || (decide (0 < b) && possible w s (b-1))
    else decide (2 ≤ b) && possible w (a :: s) (b-2)

theorem possible_of_eval {s w : List (Fin q)} (he : FusionEval s w [])
    (b : Nat) (hb : s.length + b = w.length) : possible w s b = true := by
  induction w generalizing s b with
  | nil => rfl
  | cons a w ih =>
    cases he with
    | push _ hn h =>
      have hx := enough_input h
      simp only [List.length_cons, List.length_nil] at hb hx
      rw [possible, if_neg hn, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih h (b-2) (by simp only [List.length_cons]; omega)⟩
    | pop _ h =>
      simp only [List.length_cons] at hb
      rw [possible]
      split
      · rw [Bool.or_eq_true]
        exact Or.inl (ih h b (by omega))
      · rename_i e
        exact (e rfl).elim
    | stay _ h =>
      have hx := enough_input h
      simp only [List.length_cons, List.length_nil] at hb hx
      rw [possible]
      split
      · rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨by omega, ih h (b-1) (by simp only [List.length_cons]; omega)⟩
      · rename_i e
        exact (e rfl).elim

set_option maxHeartbeats 40000000 in
theorem fifth_loses : ¬ RawMaxErases (copies seed 5) [] := by
  intro hw
  have h := possible_of_eval ((raw_max_win_iff_fusionEval _).mp hw) 75 (by decide +kernel)
  have e : possible (copies seed 5) [] 75 = false := by decide +kernel
  rw [e] at h
  contradiction

theorem spectrum (k : Nat) (hk : 0 < k) :
    RawMaxErases (copies seed k) [] ↔ k = 4 ∨ 6 ≤ k := by
  by_cases h6 : 6 ≤ k
  · exact ⟨fun _ => Or.inr h6, fun _ => all_from_six _ h6⟩
  · have hk5 : k ≤ 5 := by omega
    interval_cases k
    · exact iff_of_false seed_loses (by omega)
    · exact iff_of_false square_loses (by omega)
    · exact iff_of_false cube_loses (by omega)
    · exact iff_of_true power4_wins (by omega)
    · exact iff_of_false fifth_loses (by omega)

#print axioms spectrum


/-- A double read is the union of the identity and the one-letter relation.
The proper-stack hypothesis excludes two consecutive old equal cells. -/
theorem pair_iff (a : Fin q) (s v t : List (Fin q)) (hs : FusionProper s) :
    FusionEval s (a :: a :: v) t ↔ FusionEval s v t ∨ FusionEval s (a :: v) t := by
  constructor
  · intro h
    cases h with
    | push _ hn h =>
      cases h with
      | push _ hn' _ => exact (hn' rfl).elim
      | pop _ h => exact Or.inl h
      | stay _ h => exact Or.inr (FusionEval.push a hn h)
    | pop _ h =>
      cases h with
      | push _ _ h => exact Or.inl h
      | pop _ _ => exact (hs.1 rfl).elim
      | stay _ _ => exact (hs.1 rfl).elim
    | stay _ h => exact Or.inr h
  · rintro (h|h)
    · exact fusionEval_append (fusionEval_pair_loop s a) h
    · cases h with
      | push _ hn h => exact FusionEval.push a hn (FusionEval.stay a h)
      | pop _ h => exact FusionEval.stay a (FusionEval.pop a h)
      | stay _ h => exact FusionEval.stay a (FusionEval.stay a h)

theorem triple_iff (a : Fin q) (s v t : List (Fin q)) (hs : FusionProper s) :
    FusionEval s (a :: a :: a :: v) t ↔ FusionEval s (a :: a :: v) t := by
  rw [pair_iff a s (a :: v) t hs]
  exact ⟨fun h => h.elim (fun h1 => (pair_iff a s v t hs).mpr (Or.inr h1)) id, Or.inr⟩

theorem cap_iff (a : Fin q) (s v t : List (Fin q)) (hs : FusionProper s) (b : Nat) :
    FusionEval s (List.replicate (b+2) a ++ v) t ↔ FusionEval s (a :: a :: v) t := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have h := triple_iff a s (List.replicate b a ++ v) t hs
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    exact h.trans ih

def SameAction (x y : List (Fin q)) :=
  ∀ s t, FusionProper s → (FusionEval s x t ↔ FusionEval s y t)

theorem same_append {a b c d : List (Fin q)} (h : SameAction a b) (g : SameAction c d) :
    SameAction (a ++ c) (b ++ d) := by
  intro s t hs
  constructor
  · intro f
    obtain ⟨m,u,v⟩ := fusionEval_split f
    exact fusionEval_append ((h s m hs).mp u) ((g m t (fusionEval_preserves_proper u hs)).mp v)
  · intro f
    obtain ⟨m,u,v⟩ := fusionEval_split f
    exact fusionEval_append ((h s m hs).mpr u) ((g m t (fusionEval_preserves_proper u hs)).mpr v)

theorem same_copies {x y : List (Fin q)} (h : SameAction x y) (k : Nat) :
    SameAction (copies x k) (copies y k) := by
  induction k with
  | zero => exact fun _ _ _ => Iff.rfl
  | succ k ih => exact same_append h ih

def family (b : Nat) : List (Fin 3) :=
  [0,1,0,1,1,2,1,0,2,0,1,1,0] ++ List.replicate (b+2) 2

theorem family_spectrum (b k : Nat) (hk : 0 < k) :
    RawMaxErases (copies (family b) k) [] ↔ k = 4 ∨ 6 ≤ k := by
  have cap : SameAction (List.replicate (b+2) (2 : Fin 3)) [2,2] := by
    intro s t hs
    simpa only [List.append_nil] using cap_iff 2 s [] t hs b
  have h : SameAction (family b) seed :=
    same_append (a := ([0,1,0,1,1,2,1,0,2,0,1,1,0] : List (Fin 3)))
      (b := [0,1,0,1,1,2,1,0,2,0,1,1,0]) (fun _ _ _ => Iff.rfl) cap
  exact (raw_max_win_iff_fusionEval _).trans ((same_copies h k [] [] trivial).trans
    ((raw_max_win_iff_fusionEval _).symm.trans (spectrum k hk)))

theorem every_length (n : Nat) (hn : 15 ≤ n) :
    ∃ w : List (Fin 3), w.length = n ∧
      ∀ k : Nat, 0 < k → (RawMaxErases (copies w k) [] ↔ k = 4 ∨ 6 ≤ k) := by
  refine ⟨family (n-15), ?_, family_spectrum (n-15)⟩
  simp only [family, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

theorem two_edits : RawMaxErases ((seed.eraseIdx 5).eraseIdx 1) [] := by
  apply guided_win _ 67
  decide +kernel

theorem repair_square : RawMaxErases ((copies seed 2).eraseIdx 5) [] := by
  apply guided_win _ 16393
  decide +kernel

theorem repair_cube : RawMaxErases ((copies seed 3).eraseIdx 1) [] := by
  apply guided_win _ 8456199
  decide +kernel

theorem repair_fifth : RawMaxErases ((copies seed 5).eraseIdx 1) [] := by
  apply guided_win _ 619582687248
  decide +kernel

#print axioms every_length
#print axioms two_edits
#print axioms repair_square
#print axioms repair_cube
#print axioms repair_fifth
end LC004.PeriodicRepair
