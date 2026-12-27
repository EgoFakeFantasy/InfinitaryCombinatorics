import Formalizations.CHBracket.ClopenValue

/-!
# Continuous reading of countably many Boolean covers

The same refinement handles the whole list. At each entry the chosen
value depends on the projected finite cell. It is locally constant
and only uses inputs preceding the cut. The covers may overlap.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Segment
variable (G : Segment D s H) {p q r : H} {x y : A Λ} {b c : Completion H}

private theorem witness_eq {Q V : Type} (P : Q → V → Prop) {x y : Q} (e : x = y)
    (a : ∃ z, P x z) (b : ∃ z, P y z) : a.choose = b.choose := by
  subst y
  rfl

variable [WellFoundedLT Λ] [OrderBot Λ] {I : Type} [Countable I] {T : I → Type}

theorem read (p : H) (v : ∀ i, T i → Completion H) (cover : ∀ i, cone p ≤ ⨆ y, v i y) :
    ∃ q ≤ p, ∃ F : ∀ i, A Λ → T i, ∀ i, Flat (F i) ∧ EarlyAt s (F i) ∧
      ∀ x, G.At q x (v i (F i x)) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let R (n : ℕ) (r : Full D) := ∀ i, f i = n → ∃ y, cone (G.take r) ≤ v i y
  have down (n r u) (l : u ≤ r) (h : R n r) : R n u := by
    intro i e
    obtain ⟨y,k⟩ := h i e
    exact ⟨y,(cone_mono (G.proj.mono l)).trans k⟩
  have dense (n r) (l : r ≤ G.lift p) : ∃ u ≤ r, R n u := by
    by_cases test : ∃ i, f i = n
    · obtain ⟨i,rfl⟩ := test
      have e : G.take r ≤ p := (G.proj.mono l).trans_eq (G.section_id p)
      obtain ⟨t,tr,y,m⟩ := cone_le_iSup_iff.mp (cover i) _ e
      obtain ⟨u,ur,k⟩ := G.proj.lift r t tr
      refine ⟨u,ur,fun j h => ?_⟩
      obtain rfl := hf h
      exact ⟨y,(cone_mono k).trans m⟩
    exact ⟨r,le_rfl,fun i e => (test ⟨i,e⟩).elim⟩
  obtain ⟨r,l,U,_,ok⟩ := continuous_decisions (G.lift p) R down dense
  let C (i : I) (x : A Λ) := G.take (cell r (U (f i)) (f i) x)
  have see (i : I) (x) : ∃ y, cone (C i x) ≤ v i y := ok (f i) x i rfl
  let F (i : I) (x) := (see i x).choose
  have dep (i : I) (x y) (h : C i x = C i y) : F i x = F i y := by
    exact witness_eq (fun q a => cone q ≤ v i a) h (see i x) (see i y)
  refine ⟨G.take r,(G.proj.mono l).trans_eq (G.section_id _),F,fun i => ⟨?_,?_,?_⟩⟩
  · intro x
    exact (cell_flat r (U (f i)) (f i) x).mono fun y e => dep i y x (congrArg G.take e)
  · intro x y h
    exact dep i x y ((G.faces r _ _ x y h).trans (G.faces r _ _ y y (fun _ _ => rfl)).symm)
  intro x
  refine ⟨U (f i),f i,?_⟩
  rw [← G.faces r _ _ x x (fun _ _ => rfl)]
  exact (see i x).choose_spec

end Segment

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
