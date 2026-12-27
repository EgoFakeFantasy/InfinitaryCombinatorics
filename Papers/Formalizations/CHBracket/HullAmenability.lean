import Formalizations.CHBracket.HullTrace

/-!
# Completeness, normality and weak amenability of the trace

Three closure requests suffice. The first two produce the actual
intersection and diagonal intersection in the source. The third
selects positions using the ambient measure as a parameter.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T K G N X Y V W P C O
  a b c d e f g h i j k m n p q s t u v x y z η μ χ δ ν α β γ : S.Domain}

def MeasureRules (S : Structure.{1}) (X κ D N : S.Domain) :=
  Request X (Meet_d S κ) N ∧
  Request X (fun x _ => Diagonal_d S κ x) N ∧
  Request X (fun x _ => Selection_d S κ x D) N

theorem Layer.measure_rules {M : Scale (S := S) κ} (L : Layer M) (D : S.Domain) :
    Enforce M L.X (MeasureRules S L.X κ D) := by
  have zf := M.zf
  unfold MeasureRules
  refine Enforce.both ?_ (Enforce.both ?_ ?_)
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ meet_sat_l(κ,x,y,z)⟫
    exact ⟨T,e⟩
  · apply request_of_table M
    intro B
    obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
      ∃ x y, kpair0_sat_l(p,x,y) ∧ diagonal_sat_l(κ,x,z)⟫
    exact ⟨T,e⟩
  apply request_of_table M
  intro B
  obtainₛ T, e := ⟪t ∈ B | ∃ p z, kpair0_sat_l(t,p,z) ∧
    ∃ x y, kpair0_sat_l(p,x,y) ∧ selection_sat_l(κ,x,D,z)⟫
  exact ⟨T,e⟩

theorem all_iff (h : Fn0_d i D F) :
    Ed_all_d a D F x ↔ ∀ j, S.mem j a → ∀ A, Link_d S F j A → S.mem x A :=
  ⟨fun t _ m _ l => t _ m _ ((h.bound_l (link.mp l)).2) (link.mp l),
    fun t _ m _ _ l => t _ m _ (link.mpr l)⟩

namespace Trace
variable {M : Scale (S := S) κ} {L : Layer M} {Q : Slice L} (T₀ : Trace Q D U)
include T₀
variable (r : MeasureRules S L.X κ D Q.N)
include r

theorem complete : Completeness_d S κ Q.U U := by
  intro i m F a b c
  have h := T₀.array b c
  obtain ⟨B,k,t⟩ := T₀.measure.complete i m F h
  have e : Meet_d S κ i F B := fun x => (t x).trans
    (and_congr_right fun _ => all_iff h)
  have d := L.cut (T₀.measure.maximal.1.1 _ k)
  obtain ⟨C,v,w⟩ := r.1 _ (Q.param (Q.low _ m)) _ (Q.param a) ⟨B,L.inside _ d,e⟩
  obtain rfl := M.zfc.1.eq_of_same_members B C (fun x => (e x).trans (w x).symm)
  exact ⟨B,(T₀.read _).mpr ⟨(Q.read _).mpr ⟨v,d⟩,k⟩,e⟩

theorem normal : Normal_d S κ Q.U U := by
  intro F a b c
  have h := T₀.array b c
  obtain ⟨B,k,t⟩ := nm_diagonal_l M.zf M.ord T₀.measure.maximal T₀.measure.normal h
  have e : Diagonal_d S κ F B := fun x => (t x).trans
    (and_congr_right fun _ => all_iff h)
  have d := L.cut (T₀.measure.maximal.1.1 _ k)
  obtain ⟨C,v,w⟩ := r.2.1 _ (Q.param a) _ (Q.param a) ⟨B,L.inside _ d,e⟩
  obtain rfl := M.zfc.1.eq_of_same_members B C (fun x => (e x).trans (w x).symm)
  exact ⟨B,(T₀.read _).mpr ⟨(Q.read _).mpr ⟨v,d⟩,k⟩,e⟩

theorem amenable : Amenable_d S κ Q.U U := by
  intro F a _ _
  have zf := M.zf
  obtainₛ B, t := ⟪i ∈ κ | ∃ y ∈ D, link_sat_l(F,i,y)⟫
  have d := L.cut (A := B) (fun _ b => ((t _).mp b).1)
  obtain ⟨C,v,w⟩ := r.2.2 _ (Q.param a) _ (Q.param a) ⟨B,L.inside _ d,t⟩
  have s := L.cut (A := C) (fun _ b => ((w _).mp b).1)
  refine ⟨C,(Q.read _).mpr ⟨v,s⟩,fun i => (w i).trans (and_congr_right fun _ => ⟨?_,?_⟩)⟩
  · rintro ⟨y,m,p,h,l⟩
    have ⟨_,_,_,b,c⟩ := l
    have u := Q.tr _ (Q.tr _ a _ h) _ ((c _).mpr (.inr rfl))
    exact ⟨y,(T₀.read _).mpr ⟨Q.tr _ u _ ((b _).mpr (.inr rfl)),m⟩,p,h,l⟩
  exact fun ⟨y,m,l⟩ => ⟨y,((T₀.read _).mp m).2,l⟩

theorem local_measure (b : BooleanRules S L.X L.H Q.N) : Measure_d S κ Q.U U :=
  ⟨T₀.internal,T₀.filter b,T₀.complete r,T₀.amenable r,T₀.normal r⟩

end Trace

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
