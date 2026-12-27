import Formalizations.CHBracket.InternalNames

/-!
# Truth of membership at the two valuations

Two ground names have the same ordinary value exactly when the internal
forcing quotient identifies them. Only the first name needs to decrease.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
open InfinitaryCombinatorics.Forcing.Boolean
namespace SetForcing
open YesMetaZFC.Model.Forcing.Internal
variable {G N : TransitiveModel}


namespace Poset

abbrev points (Q : Poset G) (g : 𝕍) :=
  Name_quot_l G.model Q.carrier Q.relation Q.carrier (holds G g)

abbrev represents (Q : Poset G) (g : 𝕍) :=
  Qval_d G.model Q.carrier Q.relation Q.carrier (holds G g)

variable {Q : Poset G} {g : 𝕍} (zf : G.model.Models ZF) (gen : IsGeneric Q g)
include zf gen

theorem child_value {t : G.model.Domain} {x : Q.points g}
    (h : Q.represents g t x) {v : 𝕍} (m : v ∈ value g t.val) :
    ∃ s : G.model.Domain, Child s.val t.val ∧ value g s.val = v ∧
      ∃ y ∈ x, Q.represents g s y := by
  obtain ⟨s,p,e,k,rfl⟩ := (value_iff _ _ _).mp m
  have a := coords t.property e
  have b : Entry_d G.model ⟨_,a.1⟩ ⟨_,a.2⟩ t := (ground_entry _ _ _).mpr e
  obtain ⟨y,c⟩ := name_value_l (R := Q.relation) (z := Q.carrier) (U := holds G g)
    (name_entry_l _ (qval_name_l h) b).1
  exact ⟨⟨_,a.1⟩,⟨p,e⟩,rfl,y,
    (qval_mem_l Q.order zf (internal_filter zf gen) h).mpr ⟨_,_,b,k,c⟩,c⟩

theorem member_name {t : G.model.Domain} {x y : Q.points g}
    (h : Q.represents g t x) (m : y ∈ x) :
    ∃ s : G.model.Domain, Child s.val t.val ∧ value g s.val ∈ value g t.val ∧
      Q.represents g s y := by
  obtain ⟨s,p,e,k,c⟩ := (qval_mem_l Q.order zf (internal_filter zf gen) h).mp m
  have a := (ground_entry _ _ _).mp e
  exact ⟨s,⟨_,a⟩,(value_iff _ _ _).mpr ⟨s.val,p.val,a,k,rfl⟩,c⟩

theorem same_value {t u : G.model.Domain} {x y : Q.points g}
    (h : Q.represents g t x) (k : Q.represents g u y) :
    value g t.val = value g u.val ↔ x = y := by
  suffices ∀ r : 𝕍, ∀ (a : r ∈ G.V) (b : G.model.Domain) (i j : Q.points g),
      Q.represents g ⟨r,a⟩ i → Q.represents g b j → (value g r = value g b.val ↔ i = j) from
    this t.val t.property u x y h k
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro a b i j ri bj
    constructor
    · intro eq
      refine (extension_ext_l Q.order zf (internal_filter zf gen)).eq_of_same_members i j ?_
      intro z
      constructor
      · intro m
        obtain ⟨s,c,v,l⟩ := member_name zf gen ri m
        obtain ⟨d,_,e,w,n,o⟩ := child_value zf gen bj (eq ▸ (show _ ∈ value g r from v))
        have p := (ih s.val c s.property d z w l o).mp e.symm
        exact p.symm ▸ n
      intro m
      obtain ⟨d,_,v,o⟩ := member_name zf gen bj m
      obtain ⟨s,c,e,w,n,l⟩ := child_value zf gen ri (eq.symm ▸ v)
      have p := (ih s.val c s.property d w z l o).mp e
      exact p ▸ n
    rintro rfl
    apply ZFSet.ext
    intro z
    constructor
    · intro m
      obtain ⟨s,c,rfl,w,n,l⟩ := child_value zf gen ri m
      obtain ⟨d,_,v,o⟩ := member_name zf gen bj n
      rw [(ih s.val c s.property d w w l o).mpr rfl]
      exact v
    intro m
    obtain ⟨d,_,rfl,w,n,o⟩ := child_value zf gen bj m
    obtain ⟨s,c,v,l⟩ := member_name zf gen ri n
    rw [← (ih s.val c s.property d w w l o).mpr rfl]
    exact v

end Poset
end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
