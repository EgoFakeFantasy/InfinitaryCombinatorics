import Formalizations.UniversalNull.ForestProductCompletion
import Formalizations.UniversalNull.StateSupports

/-! The relative product over the fixed algebra. The projection π already
includes the base into the right factor. Normalize the right coordinate
of each rectangle to lie below this projection. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set InfinitaryCombinatorics.Forcing
open scoped InfinitaryCombinatorics.Forcing

theorem lift_cones {P : Type*} [Preorder P] (e : P ≃o P) :
    ∃ f : Completion P ≃o Completion P, ∀ p, f (cone p) = cone (e p) := by
  have d (x : Completion P) : spanned (fun t => cone (e t)) x := by
    apply span_of_dense
    intro y hy
    obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 y hy
    exact ⟨e.symm p,by rw [e.apply_symm_apply]; exact cone_pos _,by rwa [e.apply_symm_apply]⟩
  have comp (p q : P) : Disjoint (cone (e p)) (cone (e q)) ↔ Disjoint (cone p) (cone q) := by
    rw [disjoint_iff,disjoint_iff]
    apply not_iff_not.mp
    change cone (e p) ⊓ cone (e q) ≠ ⊥ ↔ cone p ⊓ cone q ≠ ⊥
    rw [cone_compat,cone_compat]
    constructor
    · rintro ⟨z,h,k⟩
      exact ⟨e.symm z,e.symm_apply_le.mpr h,e.symm_apply_le.mpr k⟩
    rintro ⟨z,h,k⟩
    exact ⟨e z,e.monotone h,e.monotone k⟩
  obtain ⟨f,eq,_,sur⟩ := fixed_compare cone (fun t => cone (e t))
    (fun _ : Unit => OrderIso.refl _) cone_span (fun _ _ => rfl) (fun x _ => d x) comp
  exact ⟨OrderIso.ofSurjective f (fun x => (sur x).mpr fun _ => rfl),eq⟩

namespace Relative
variable {Y T G : Type*} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra T]
    (π : Y → T) (act : G → Y ≃o Y)

abbrev Tile := {p : Y × T // p.2 ≠ ⊥ ∧ p.2 ≤ π p.1}

def tileMove (eq : ∀ g y, π (act g y) = π y) (g : G) : Tile π ≃o Tile π where
  toFun p := ⟨(act g p.val.1,p.val.2),p.property.1,by simpa [eq] using p.property.2⟩
  invFun p := ⟨((act g).symm p.val.1,p.val.2),p.property.1,by
    have e := eq g ((act g).symm p.val.1)
    rw [(act g).apply_symm_apply] at e
    exact p.property.2.trans e.le⟩
  left_inv p := Subtype.ext (Prod.ext ((act g).symm_apply_apply _) rfl)
  right_inv p := Subtype.ext (Prod.ext ((act g).apply_symm_apply _) rfl)
  map_rel_iff' := by
    intro p q
    exact and_congr (act g).le_iff_le Iff.rfl

def right (t : T) : Completion (Tile π) := ⨆ p : Tile π, ⨆ (_ : p.val.2 ≤ t), cone p

theorem below_right (p : Tile π) {t : T} (le : p.val.2 ≤ t) : cone p ≤ right π t :=
  le_iSup₂_of_le p le le_rfl

theorem right_disjoint (unit : π ⊤ = ⊤) (s t : T) :
    Disjoint (right π s) (right π t) ↔ Disjoint s t := by
  constructor
  · intro d
    by_contra h
    let p : Tile π := ⟨(⊤,s ⊓ t),fun e => h (disjoint_iff.mpr e),by simp [unit]⟩
    exact cone_pos p (bot_unique (d (below_right π p inf_le_left) (below_right π p inf_le_right)))
  intro h
  simp only [right,iSup_disjoint_iff,disjoint_iSup_iff]
  intro p hp q hq
  rw [disjoint_iff]
  by_contra ne
  obtain ⟨r,rp,rq⟩ := cone_compat.mp ne
  exact r.property.1 (bot_unique (h (rp.2.trans hq) (rq.2.trans hp)))

variable (eq : ∀ g y, π (act g y) = π y) (β : G → Completion (Tile π) ≃o Completion (Tile π))
    (move : ∀ g p, β g (cone p) = cone (tileMove π act eq g p))
include move

theorem right_fixed (t : T) (g : G) : β g (right π t) = right π t := by
  unfold right
  simp only [map_iSup,move]
  exact (tileMove π act eq g).surjective.iSup_comp (fun p => ⨆ _ : p.val.2 ≤ t, cone p)

theorem orbit_tile (sat : ∀ y z, π z ⊓ π y ≤ ⨆ g, π (z ⊓ act g y)) (p : Tile π) :
    right π p.val.2 ≤ ⨆ g, β g (cone p) := by
  simp only [right,move]
  apply iSup_le
  intro q
  apply iSup_le
  intro h
  apply cone_le_iSup_iff.mpr
  intro r hr
  have le := le_inf r.property.2 ((hr.2.trans h).trans p.property.2)
  have ne : ∃ g, r.val.2 ⊓ π (r.val.1 ⊓ act g p.val.1) ≠ ⊥ := by
    by_contra! no
    apply r.property.1
    rw [← inf_eq_left.mpr (le.trans (sat _ _)),inf_iSup_eq]
    simp [no]
  obtain ⟨g,hg⟩ := ne
  let w : Tile π := ⟨(r.val.1 ⊓ act g p.val.1,r.val.2 ⊓ π (r.val.1 ⊓ act g p.val.1)),hg,inf_le_right⟩
  exact ⟨w,⟨inf_le_left,inf_le_left⟩,g,cone_mono ⟨inf_le_right,inf_le_left.trans (hr.2.trans h)⟩⟩


theorem right_range (unit : π ⊤ = ⊤) (sat : ∀ y z, π z ⊓ π y ≤ ⨆ g, π (z ⊓ act g y)) :
    (∀ s, right π (sSup s) = sSup (right π '' s)) ∧ Function.Injective (right π) ∧
      ∀ x, x ∈ range (right π) ↔ ∀ g, β g x = x := by
  have span (x) (hx : ∀ g, β g x = x) : spanned (right π) x := by
    refine ⟨fun _ h => h.1,?_⟩
    intro y hy
    apply (cone_span x).2
    rintro _ ⟨le,p,rfl⟩
    have h : right π p.val.2 ≤ x := (orbit_tile π act eq β move sat p).trans
      (iSup_le fun g => ((β g).monotone le).trans_eq (hx g))
    exact (below_right π p le_rfl).trans (hy ⟨h,_,rfl⟩)
  obtain ⟨f,hf,s,r⟩ := fixed_compare id (right π) β
    (span_of_dense (fun x hx => ⟨x,hx,le_rfl⟩)) (right_fixed π act eq β move) span
    (right_disjoint π unit)
  have same : right π = ⇑f := funext fun t => (hf t).symm
  rw [same]
  exact ⟨s,f.injective,r⟩

omit move in
theorem relative_fixed {U : Type*} [CompleteBooleanAlgebra U]
    (i : BoundedLatticeHom U Y) (j : CompleteLatticeHom U T)
    (proj : Y → U) (adj : GaloisConnection proj i)
    (faithful : Function.Injective i)
    (fix : ∀ g r, act g (i r) = i r)
    (orbit : ∀ y, (⨆ g, act g y) = i (proj y)) :
    let π := fun y => j (proj y)
    ∃ eq : ∀ g y, π (act g y) = π y, ∃ β : G → Completion (Tile π) ≃o Completion (Tile π),
      (∀ g p, β g (cone p) = cone (tileMove π act eq g p)) ∧
      (∀ s, right π (sSup s) = sSup (right π '' s)) ∧ Function.Injective (right π) ∧
      ∀ x, x ∈ range (right π) ↔ ∀ g, β g x = x := by
  let P := fun y => j (proj y)
  have inv (g y) : P (act g y) = P y := by
    apply congrArg j
    apply le_antisymm
    · apply (adj _ _).mpr
      exact ((act g).monotone (adj.le_u_l y)).trans_eq (fix _ _)
    apply (adj _ _).mpr
    apply (act g).le_iff_le.mp
    rw [fix]
    exact adj.le_u_l _
  choose γ hγ using fun g => lift_cones (tileMove P act inv g)
  refine ⟨inv,γ,hγ,right_range P act inv γ hγ ?_ ?_⟩
  · have eq : proj ⊤ = ⊤ := faithful (top_unique (adj.le_u_l ⊤) |>.trans (map_top i).symm)
    simp [P,eq]
  intro y z
  have cross (r : U) : proj z ⊓ r ≤ proj (z ⊓ i r) := by
    have h : proj z ≤ proj (z ⊓ i r) ⊔ rᶜ := by
      apply (adj _ _).mpr
      rw [map_sup,map_compl']
      calc
        z = z ⊓ i r ⊔ z ⊓ (i r)ᶜ := sup_inf_inf_compl.symm
        _ ≤ _ := sup_le_sup (adj.le_u_l _) inf_le_right
    exact (inf_le_inf_right r h).trans (by simp [inf_sup_right])
  simp only [P,← map_inf,← map_iSup]
  have mono : Monotone j := fun _ _ h => inf_eq_left.mp (by rw [← map_inf,inf_eq_left.mpr h])
  apply mono
  have h := cross (proj y)
  rw [← orbit,inf_iSup_eq,adj.l_iSup] at h
  exact h

end Relative

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
