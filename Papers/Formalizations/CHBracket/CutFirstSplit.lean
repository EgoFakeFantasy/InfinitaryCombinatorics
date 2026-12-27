import Formalizations.CHBracket.CutTrees

/-!
# The first new coordinate is a splitting coordinate

Every limit index in the original history is even. A bounded formulation
of the resulting order law applies at the critical point in the first
copy, even though it was not an index of the original system.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}

set_predicate AtLimits_d / atLimits_m (k B R L) in S :=
  ⟪∀ i ∈ k, (∀ x ∈ i, ∃ y ∈ i, x ∈ y) →
    ∃ j ∈ k, i ∈ j ∧ (∀ y ∈ j, y ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(y,i)) ∧
      flexible_sat_l(k,B,R,L,i,j)⟫

theorem atLimits_delta {n} (k B R L : Term n) : (atLimits_m k B R L).IsDelta0 :=
  .forallMem _ <| .imp (.forallMem _ <| .existsMem _ (.mem ..)) <|
    .existsMem _ <| .conj (.mem ..) <| .conj
    (.forallMem _ <| .disj (.mem ..) (.atom ..)) (flexible_delta ..)

theorem Presentation.at_limits {π : Filtration S} {P : Run S π.k} (h : P.Row π.k D V)
    (C : Presentation (pairing P.z) π.k D V P.F π.B π.R π.L F)
    (count : CountableModels.SetForcing.Enumerated S) (lim : S.IsLimitOrdinal π.k) :
    AtLimits_d (S := S) π.k π.B π.R π.L := by
  intro i ik m
  have z := ZFC.models_zf_l P.z
  have k₀ := ZF.modelsKP z
  obtain ⟨j,e⟩ := KP.exists_successor k₀ i
  have jk := oc_succ_in_lim_l k₀ lim ik e
  refine ⟨j,jk,e.predecessor_mem,fun y hy => ((e y).mp hy).imp_right
    (fun c => P.z.1.eq_of_same_members _ _ c),?_⟩
  obtain ⟨γ,a | a⟩ := parity P.z (π.ord.mem ik)
  · obtain ⟨E,H,b⟩ := P.initial h ik
    obtain ⟨X,Y,d⟩ := P.initial h jk
    exact Presentation.flexible h C count jk e b d (P.sacks a e b d)
  obtain ⟨_,_,_,v,_,one,_,_,add⟩ := a
  have s := (ZF.ordinalAddition_one_iff z (kp_pair_l k₀) one).mp add
  obtain ⟨y,yi,vy⟩ := m _ s.predecessor_mem
  rcases (s _).mp yi with yv | eq
  · exact (KP.mem_irrefl_d k₀ v (((π.ord.mem ik).mem s.predecessor_mem).transitive _ yv _ vy)).elim
  exact (KP.mem_irrefl_d k₀ v ((eq _).mp vy)).elim

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem at_limits (k B R L : M.X.Domain) :
    AtLimits_d (S := M.X) k B R L ↔ AtLimits_d (S := S) k.val B.val R.val L.val := by
  let ρ : Env M.X 4 := ⟨![k,B,R,L],fun _ => k⟩
  exact (atLimits_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((M.delta (atLimits_delta ..) ρ).trans (atLimits_sat_l M.z.1 _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem at_limits (k B R L : M.X.Domain) :
    AtLimits_d k.val B.val R.val L.val ↔
      AtLimits_d (e.map k).val (e.map B).val (e.map R).val (e.map L).val := by
  let ρ : Env M.X 4 := ⟨![k,B,R,L],fun _ => k⟩
  rw [← M.at_limits k B R L,← N.at_limits (e.map k) (e.map B) (e.map R) (e.map L)]
  exact (atLimits_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((e.transfer (atLimits_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).trans
      (atLimits_sat_l N.ext _ _ _ _ _))

end Embedding

theorem Filtration.limit_split (π : Filtration S) (h : AtLimits_d (S := S) π.k π.B π.R π.L)
    (ik : S.mem i π.k) (lim : S.IsLimitOrdinal i) :
    ∃ j, S.mem j π.k ∧ S.SuccessorOf j i ∧ π.Flexible i j := by
  obtain ⟨j,m,d,l,f⟩ := h i ik lim.2.2
  refine ⟨j,m,fun y => ⟨fun hy => (l y hy).imp_right (fun (e : y = i) t => by rw [e]),?_⟩,f⟩
  rintro (e|e)
  · exact (π.ord.mem m).transitive _ d _ e
  exact (π.z.1.eq_of_same_members _ _ e).symm ▸ d

theorem Lifted.first_split (T : Lifted S κ w)
    (h : AtLimits_d (S := S) κ T.ground.B T.ground.R T.ground.L)
    (lim : S.IsLimitOrdinal κ) :
    ∃ j, S.mem j T.κ₁ ∧ S.SuccessorOf j κ ∧ T.first.Flexible κ j :=
  T.first.limit_split ((T.j₁.at_limits T.W.K T.B T.R T.L).mp h) T.move lim

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
