import Formalizations.CHBracket.RelativeRectangle

/-!
# No injection of the cardinal into a smaller power set

The incidence matrix alone is placed in the source. Two different rows
of the alleged injection agree everywhere on their common domain.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

variable (z : S.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
include z

theorem incidence (f κ : S.Domain) :
    ∃ R, GridSubset (S := S) κ R ∧
      ∀ x i, Rd_entry_d x i R ↔ S.mem x κ ∧ S.mem i κ ∧
        ∃ y, Rd_entry_d x y f ∧ S.mem i y := by
  have Z := ZFC.models_zf_l z
  obtainₛ R, r, t := ⟪x, i ∈ κ | ∃ y, Rd_entry_d(x,y,f) ∧ i ∈ y⟫ using J
  refine ⟨R,?_,t⟩
  intro p m
  obtain ⟨a,b,e⟩ := r.1 _ m
  have h := (t a b).mp ⟨p,e,m⟩
  exact ⟨a,h.1,b,h.2.1,e⟩

theorem no_injection_of_block {a P} (p : S.IsPowerSetOf P a) (m : S.mem a κ)
    (block : ∀ R, GridSubset (S := S) κ R → ∃ W : Frame (S := S) κ, ∃ C, S.mem C W.D ∧
      ∀ x, S.mem x C → ∀ i, S.mem i a → (Rd_entry_d x i R ↔ Bit_d (S := S) κ W.D R i)) :
    ¬ S.CardinalLessOrEqual J κ P := by
  rintro ⟨f,g⟩
  obtain ⟨R,r,b⟩ := incidence z f κ
  obtain ⟨W,C,c,v⟩ := block _ r
  have rows (x : S.Domain) (t : S.mem x C) (y) (e : Rd_entry_d x y f) (i)
      (m' : S.mem i a) : S.mem i y ↔ Bit_d (S := S) κ W.D R i := by
    refine Iff.trans ?_ (v _ t i m')
    rw [b]
    refine ⟨fun k => ⟨(W.internal _ c).2 _ t,W.ord.transitive _ m _ m',_,e,k⟩,?_⟩
    rintro ⟨_,_,y',e',j⟩
    exact g.1.1.2 x y' y e' e ▸ j
  obtain ⟨i,j,s,t,n⟩ := W.two_points c
  obtain ⟨x,hx,q⟩ := g.1.2.2 _ ((W.internal _ c).2 _ s)
  obtain ⟨y,hy,w⟩ := g.1.2.2 _ ((W.internal _ c).2 _ t)
  have eq : x = y := by
    apply z.1.eq_of_same_members
    intro d
    have same (a : S.mem d _) := (rows _ s _ q d a).trans (rows _ t _ w d a).symm
    exact ⟨fun k => (same ((p _).mp hx _ k)).mp k,fun k => (same ((p _).mp hy _ k)).mpr k⟩
  exact n (g.2 i j y (eq ▸ q) w)

theorem no_injection (h : StrongAt_d S κ) {a P} (m : S.mem a κ) (p : S.IsPowerSetOf P a) :
    ¬ S.CardinalLessOrEqual J κ P := by
  apply no_injection_of_block z p m
  intro R r
  obtain ⟨W,u⟩ := relation_source z h r
  exact ⟨W.toFrame,W.block u m⟩

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
