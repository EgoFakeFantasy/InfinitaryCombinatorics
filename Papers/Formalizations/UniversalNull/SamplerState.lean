import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Zorn

/-! Boolean-valued ultrafilter states. A single choice works for every
old event, including when the prescribed demands are not jointly generic.
No preservation of infinite joins by the resulting state is asserted. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open Set

variable {A B : Type*} [BooleanAlgebra A] [CompleteBooleanAlgebra B]

def Consistent (u : A → B) : Prop :=
  u ⊥ = ⊥ ∧ u ⊤ = ⊤ ∧ Monotone u ∧ ∀ x y, u x ⊓ u y ≤ u (x ⊓ y)

private theorem maximal_extension {u : A → B} (h : Consistent u) :
    ∃ m : A → B, u ≤ m ∧ Maximal Consistent m := by
  refine zorn_le_nonempty₀ {v : A → B | Consistent v} ?_ u h
  intro s sub chain v hv
  let m := fun x => ⨆ f : s, f.val x
  have upper (f : s) : f.val ≤ m := fun x => le_iSup (fun g : s => g.val x) f
  have good (f : s) : Consistent f.val := sub f.property
  refine ⟨m,⟨?_,?_,?_,?_⟩,fun f hf => upper ⟨f,hf⟩⟩
  · exact bot_unique (iSup_le fun f => (good f).1.le)
  · exact top_unique ((good ⟨v,hv⟩).2.1.ge.trans (upper ⟨v,hv⟩ _))
  · intro x y le
    exact iSup_le fun f => ((good f).2.2.1 le).trans (upper f _)
  intro x y
  unfold m
  rw [iSup_inf_eq]
  apply iSup_le
  intro f
  rw [inf_iSup_eq]
  apply iSup_le
  intro g
  rcases chain.total f.property g.property with e|e
  · exact (inf_le_inf (e x) le_rfl).trans (((good g).2.2.2 x y).trans (upper g _))
  exact (inf_le_inf le_rfl (e y)).trans (((good f).2.2.2 x y).trans (upper f _))

private theorem decides {u : A → B} (h : Maximal Consistent u) (a : A) :
    u aᶜ = (u a)ᶜ := by
  obtain ⟨h0,h1,mono,meet⟩ := h.1
  let v := fun x => u x ⊔ (u (a ⊔ x) ⊓ (u a)ᶜ)
  have le : u ≤ v := fun _ => le_sup_left
  have hv : Consistent v := by
    refine ⟨by simp [v,h0],top_unique (h1.ge.trans (le _)),?_,?_⟩
    · intro x y e
      exact sup_le_sup (mono e) (inf_le_inf (mono (sup_le_sup le_rfl e)) le_rfl)
    intro x y
    have bnd : u (a ⊔ x) ⊓ u (a ⊔ y) ≤ u (a ⊔ (x ⊓ y)) := by
      rw [sup_inf_left]
      exact meet _ _
    have up (z) : v z ≤ u (a ⊔ z) := sup_le (mono le_sup_right) inf_le_left
    have cut : v x ⊓ v y ≤ u (a ⊔ (x ⊓ y)) := (inf_le_inf (up x) (up y)).trans bnd
    have on (z) : v z ⊓ u a ≤ u z := by
      simp [v,inf_sup_right,inf_assoc]
    rw [← sup_inf_inf_compl (x := v x ⊓ v y) (y := u a)]
    refine sup_le (le_trans ?_ (le (x ⊓ y))) ((inf_le_inf cut le_rfl).trans le_sup_right)
    exact (le_inf ((inf_le_inf inf_le_left le_rfl).trans (on x))
      ((inf_le_inf inf_le_right le_rfl).trans (on y))).trans (meet x y)
  apply le_antisymm
  · apply le_compl_iff_disjoint_right.mpr
    exact disjoint_iff.mpr (bot_unique ((meet aᶜ a).trans (by simp [h0])))
  exact le_trans (by simp [v,h1] : (u a)ᶜ ≤ v aᶜ) (h.2 hv le _)

theorem extend {u : A → B} (h : Consistent u) :
    ∃ s : BoundedLatticeHom A B, u ≤ ⇑s := by
  obtain ⟨v,le,hv⟩ := maximal_extension h
  obtain ⟨h0,h1,mono,meet⟩ := hv.1
  have inf (x y) : v (x ⊓ y) = v x ⊓ v y :=
    le_antisymm (le_inf (mono inf_le_left) (mono inf_le_right)) (meet x y)
  have sup (x y) : v (x ⊔ y) = v x ⊔ v y := by
    rw [← compl_compl (x ⊔ y),decides hv,compl_sup,inf,decides hv,decides hv]
    simp
  exact ⟨{ toFun := v, map_top' := h1, map_bot' := h0, map_inf' := inf, map_sup' := sup },le⟩

/-- Extend compatible Boolean-valued demands. The index family can be
a forcing presentation rather than a subalgebra. -/
theorem extend_demands {ι : Type*} (p : ι → A) (q : ι → B)
    (unit : ∃ i, q i = ⊤) (zero : ∀ i, p i = ⊥ → q i = ⊥)
    (meet : ∀ i j, ∃ k, p k ≤ p i ⊓ p j ∧ q i ⊓ q j ≤ q k) :
    ∃ s : BoundedLatticeHom A B, ∀ i, q i ≤ s (p i) := by
  let u := fun x => ⨆ i, ⨆ _ : p i ≤ x, q i
  have le (i x) (h : p i ≤ x) : q i ≤ u x :=
    le_iSup_of_le i (le_iSup_of_le h le_rfl)
  have h : Consistent u := by
    refine ⟨bot_unique (iSup_le fun i => iSup_le fun h => (zero i (bot_unique h)).le),?_,?_,?_⟩
    · obtain ⟨i,h⟩ := unit
      exact top_unique (h.ge.trans (le i _ le_top))
    · intro x y xy
      exact iSup_le fun i => iSup_le fun h => le i _ (h.trans xy)
    intro x y
    unfold u
    rw [iSup_inf_eq]
    apply iSup_le
    intro i
    rw [iSup_inf_eq]
    apply iSup_le
    intro hi
    rw [inf_iSup_eq]
    apply iSup_le
    intro j
    rw [inf_iSup_eq]
    apply iSup_le
    intro hj
    obtain ⟨k,hk,hq⟩ := meet i j
    exact hq.trans (le k _ (hk.trans (inf_le_inf hi hj)))
  obtain ⟨s,hs⟩ := extend h
  exact ⟨s,fun i => (le i _ le_rfl).trans (hs _)⟩

private theorem exact_of_both {C : Type*} [BooleanAlgebra C]
    (s : BoundedLatticeHom A B) (f : BoundedLatticeHom C A) (u : BoundedLatticeHom C B)
    (lo : ∀ x, u x ≤ s (f x)) (x : C) : s (f x) = u x := by
  have high := lo xᶜ
  rw [map_compl',map_compl',map_compl'] at high
  exact le_antisymm (compl_le_compl_iff_le.mp high) (lo x)

theorem two_columns {C D : Type*} [BooleanAlgebra C] [BooleanAlgebra D]
    (f : BoundedLatticeHom C A) (g : BoundedLatticeHom D A)
    (u : BoundedLatticeHom C B) (v : BoundedLatticeHom D B)
    (compat : ∀ x y, f x ⊓ g y = ⊥ → u x ⊓ v y = ⊥) :
    ∃ s : BoundedLatticeHom A B, (∀ x, s (f x) = u x) ∧ ∀ y, s (g y) = v y := by
  obtain ⟨s,h⟩ := extend_demands (fun i : C × D => f i.1 ⊓ g i.2)
    (fun i => u i.1 ⊓ v i.2) ⟨(⊤,⊤),by simp⟩ (fun i => compat _ _)
    (fun i j => ⟨(i.1 ⊓ j.1,i.2 ⊓ j.2),by simp [inf_inf_inf_comm],by simp [inf_inf_inf_comm]⟩)
  exact ⟨s,exact_of_both s f u (fun x => by simpa using h (x,⊤)),
    exact_of_both s g v (fun y => by simpa using h (⊤,y))⟩

/-- A correct square transports the two-valued state without reselecting
any old value. The reduction can be chosen separately for each old event. -/
theorem lift_square {C D R : Type*} [BooleanAlgebra C] [BooleanAlgebra D] [BooleanAlgebra R]
    (f : BoundedLatticeHom C A) (g : BoundedLatticeHom D A)
    (i : BoundedLatticeHom R C) (j : BoundedLatticeHom R D)
    (u : BoundedLatticeHom C B) (v : BoundedLatticeHom D B)
    (agree : ∀ r, u (i r) = v (j r))
    (correct : ∀ x, ∃ r, x ≤ i r ∧ ∀ y, f x ⊓ g y = ⊥ → j r ⊓ y = ⊥) :
    ∃ s : BoundedLatticeHom A B, (∀ x, s (f x) = u x) ∧ ∀ y, s (g y) = v y := by
  apply two_columns
  intro x y dis
  obtain ⟨r,above,proj⟩ := correct x
  have h : u x ≤ v (j r) := (show u x ≤ u (i r) from inf_eq_left.mp (by rw [← map_inf, inf_eq_left.mpr above])).trans (agree r).le
  exact bot_unique ((inf_le_inf h le_rfl).trans (by rw [← map_inf,proj y dis,map_bot]))

/-- At limits, agreement on common refinements gives a state on
the completion extending the whole directed diagram. -/
theorem lift_limit {ι : Type*} [Nonempty ι] {C : ι → Type*} [∀ i, BooleanAlgebra (C i)]
    (f : ∀ i, BoundedLatticeHom (C i) A) (u : ∀ i, BoundedLatticeHom (C i) B)
    (faithful : ∀ i, Function.Injective (f i))
    (joint : ∀ i j (x : C i) (y : C j), ∃ k, ∃ z : C k,
      f k z = f i x ⊓ f j y ∧ u k z = u i x ⊓ u j y) :
    ∃ s : BoundedLatticeHom A B, ∀ i x, s (f i x) = u i x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨s,h⟩ := extend_demands (fun p : Σ i, C i => f p.1 p.2)
    (fun p => u p.1 p.2) ⟨⟨i,⊤⟩,map_top _⟩
    (fun p e => by
      have z : p.2 = ⊥ := faithful p.1 (e.trans (map_bot _).symm)
      exact (congrArg (u p.1) z).trans (map_bot _))
    (fun p q => by
      obtain ⟨k,z,a,b⟩ := joint p.1 q.1 p.2 q.2
      exact ⟨⟨k,z⟩,a.le,b.ge⟩)
  exact ⟨s,fun j => exact_of_both s (f j) (u j) (fun x => h ⟨j,x⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
