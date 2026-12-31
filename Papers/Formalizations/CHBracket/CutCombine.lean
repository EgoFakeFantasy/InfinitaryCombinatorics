import Formalizations.CHBracket.CutBranches
import Formalizations.CHBracket.LiftedFiltration

/-! # Binary amalgamation in both lifted filtrations -/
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

namespace Presentation
variable {π : Filtration S} {P : Run S π.k} (h : P.Row π.k D V)
    (C : Presentation (pairing P.z) π.k D V P.F π.B π.R π.L F)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
include h C

theorem combines : Combines_d (S := S) π.k π.B π.R π.L := by
  intro i ik p hp q hq a _ b _ u _ ap bq hu div
  have o := (P.stable h).1.order
  obtain ⟨X,Y,d⟩ := P.initial h ik
  obtain ⟨p',mp,cp⟩ := C.onto _ hp
  obtain ⟨q',mq,cq⟩ := C.onto _ hq
  obtain ⟨a',ma,ca,fa⟩ := decode h C ik d cp ap
  obtain ⟨b',mb,cb,fb⟩ := decode h C ik d cq bq
  have ne : i ≠ π.k := fun t =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) π.k (t ▸ ik)
  obtain ⟨u',mu,cu⟩ := P.from_level C d (hu.2.resolve_left ne)
  have k := lower_fork h C d ma mb mu ca cb cu div
  obtain ⟨r',fr,g,f,j,e⟩ := amalgamate d h k mp mq fa fb
  obtain ⟨r,mr,cr⟩ := C.fn.2.2 _ g.root
  refine ⟨r,mr,encode h C ik d cr mu cu fr,upper_fork h C cp cq cr g,
    upper_guard h C ca cp cr f,upper_guard h C cb cq cr j,?_⟩
  intro s hs x _ sx ps qs ux
  obtain ⟨s',ms,cs⟩ := C.onto _ hs
  obtain ⟨x',mx,cx,fx⟩ := decode h C ik d cs sx
  exact (C.read_order o cr cs).mpr (e _ _ ms fx
    (((final_link d h).order _ _ mu mx).mp ((C.read_order o cu cx).mp ux))
    ((C.read_order o cp cs).mp ps) ((C.read_order o cq cs).mp qs))

end Presentation

namespace TransitiveModel
variable (M : TransitiveModel S)

theorem combines (k B R L : M.X.Domain) :
    Combines_d (S := M.X) k B R L ↔ Combines_d (S := S) k.val B.val R.val L.val := by
  let ρ : Env M.X 4 := ⟨![k,B,R,L],fun _ => k⟩
  exact (combines_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((M.delta (combines_delta ..) ρ).trans (combines_sat_l M.z.1 _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem combines (k B R L : M.X.Domain) :
    Combines_d k.val B.val R.val L.val ↔
      Combines_d (e.map k).val (e.map B).val (e.map R).val (e.map L).val := by
  let ρ : Env M.X 4 := ⟨![k,B,R,L],fun _ => k⟩
  rw [← M.combines k B R L,← N.combines (e.map k) (e.map B) (e.map R) (e.map L)]
  exact (combines_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((e.transfer (combines_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).trans
      (combines_sat_l N.ext _ _ _ _ _))

end Embedding

abbrev Filtration.Combines (π : Filtration S) :=
  Combines_d (S := S) π.k π.B π.R π.L

theorem Lifted.combines (T : Lifted S κ w) (h : T.ground.Combines) :
    T.first.Combines ∧ T.second.Combines :=
  ⟨(T.j₁.combines T.W.K T.B T.R T.L).mp h,(T.j₂.combines T.W.K T.B T.R T.L).mp h⟩

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
