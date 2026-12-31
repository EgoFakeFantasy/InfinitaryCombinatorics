import Formalizations.CHBracket.ArbitraryGround
import Formalizations.CHBracket.AlternatingRule
import LongModels

/-!
# Deciding the second uncountable ordinal after the CH collapse

A condition in the first forcing decides which ground ordinal will
index the vertices. This lets the second forcing use a checked set of
edges even if the original second uncountable cardinal has collapsed.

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

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Cohen
open Object CountableModels.SetForcing
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open YesMetaZFC.SetTheory.Pmax.Prep
variable {w k c J o l b p q r s t u v x y z i j n m a d P F G H U W I D L T E Y₀ X₀ : S.Domain}


variable (I : kpair_convention_l.Interpretation S) in
set_predicate Stage_d / stage_m (c) bound in S using I :=
  ⟪∃ w k P, groundCH_sat_l(w,k,c,P)⟫

include Z in
theorem choose_index (count : Enumerated S) :
    ∃ B R b d, Cond_order_d S B R B ∧ S.mem b B ∧ S.IsOrdinal d ∧
      ∀ U, Generic_d S B R B U → U b →
        let N := extension_l S (ZFC.models_zf_l Z) B R B U
        ∀ (z : N.Models ZFC) (e : S.Domain → N.Domain),
          (∀ a s, Check_d S b a s → Qval_d S B R B U s (e a)) →
          Stage_d (pairing z) (e d) := by
  have h := ZFC.models_zf_l Z
  obtain ⟨B,R,O,⟨p,hp,ne⟩,all⟩ := ch_forcing_l S Z
  obtain ⟨f,onto⟩ := count
  obtain ⟨U,g,gp⟩ := internal_generic_l O f onto hp ne
  let N := extension_l S h B R B U
  have z : N.Models ZFC := preserves_zfc_l O Z g
  obtain ⟨e,chk,_,_,ord⟩ := check_map_ordinals_l O h g gp
  have ch := (all U g).2 _ (.inr rfl)
  obtain ⟨w,k,c,P,data⟩ := ch_data z ((YesMetaZFC.SetTheory.ch_sat_l (pairing z) z.1 _).mp
    ((at_env _ (e p)).mp ch))
  obtain ⟨d,od,rfl⟩ := (ord c).mp data.2.2.1.1
  obtain ⟨s,cs,_,_⟩ := zf_check_l S h hp d
  let ρ := (Definable.nilEnv p).push s
  let η := (Definable.nilEnv (e p)).push (e d)
  have v : ∀ i, Qval_d S B R B U (ρ.bound i) (η.bound i) :=
    Fin.cases (chk d s cs) (fun i => Fin.elim0 i)
  have sat := (stage_sat_l (pairing z) z.1 η).mpr ⟨w,k,P,data⟩
  obtain ⟨q,gq,pr⟩ := (forcing_closed_truth_l h O g stage_m stage_m_freeClosed ρ η v).mpr sat
  obtain ⟨b,gb,bp,bq⟩ := g.directed _ _ gp gq
  refine ⟨B,R,b,d,O,(g.proper b gb).1,od,?_⟩
  intro V j jb N' z' e' ck
  have jp := j.upward b p jb hp bp
  have jq := j.upward b q jb (g.proper q gq).1 bq
  obtain ⟨i,t,_,_⟩ := check_map_l O h j jp
  have eq := (gval_check_map_l O h j jp i t d (e' d)).mp
    ((gval_check_map_l O h j jb e' ck d (e' d)).mpr rfl)
  let θ := (Definable.nilEnv (e' p)).push (e' d)
  have v' : ∀ a, Qval_d S B R B V (ρ.bound a) (θ.bound a) :=
    Fin.cases (show Qval_d S B R B V s (e' d) from eq ▸ t d s cs) (fun i => Fin.elim0 i)
  exact (stage_sat_l (pairing z') z'.1 θ).mp
    ((forcing_closed_truth_l h O j stage_m stage_m_freeClosed ρ θ v').mp ⟨q,jq,pr⟩)

end Cohen
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
