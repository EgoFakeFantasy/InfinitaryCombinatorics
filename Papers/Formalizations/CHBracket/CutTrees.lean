import Formalizations.CHBracket.CutFlexible
import Formalizations.CHBracket.FactorSplit
import Formalizations.CHBracket.CutRaise

/-! # All the actual Sacks stages satisfy the bounded local law -/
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

theorem flexible {E H : S.Domain} (count : CountableModels.SetForcing.Enumerated S)
    (jk : S.mem j π.k) (succ : S.SuccessorOf j i)
    (b₀ : P.Row i E H) (d : P.Row j X Y) (step : P.TreeStep i E H X Y) :
    π.Flexible i j := by
  obtain ⟨J₀,sacks⟩ := tree_transition count b₀ d succ step
  have ij := succ.predecessor_mem
  have ik := π.ord.transitive _ jk _ ij
  have l := final_link d h
  have o := (P.stable h).1.order
  have ne : j ≠ π.k := fun t =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) π.k (t ▸ jk)
  intro p _ lp x _ xp
  obtain ⟨p',hp,cp⟩ := P.from_level C d (lp.2.resolve_left ne)
  obtain ⟨x',hx,cx,f⟩ := decode h C ik b₀ cp xp
  obtain ⟨s,g⟩ := J₀.decode hp f
  constructor
  · obtain ⟨q',r',hq,hr,xq,xr,qp,rp,a⟩ := J₀.split sacks g
    obtain ⟨q,mq,cq⟩ := C.fn.2.2 _ (l.mem _ hq)
    obtain ⟨r,mr,cr⟩ := C.fn.2.2 _ (l.mem _ hr)
    exact ⟨q,mq,r,mr,⟨⟨mq,.inr (P.on_level C jk d hq cq)⟩,
      encode h C ik b₀ cq hx cx xq,(C.read_order o cq cp).mpr ((l.order _ _ hq hp).mpr qp)⟩,
      ⟨⟨mr,.inr (P.on_level C jk d hr cr)⟩,encode h C ik b₀ cr hx cx xr,
        (C.read_order o cr cp).mpr ((l.order _ _ hr hp).mpr rp)⟩,
      encode_apart h C cq cr (raise_apart P.z l hq hr a)⟩
  intro q _ lq xq a
  obtain ⟨q',hq,cq⟩ := P.from_level C d (lq.2.resolve_left ne)
  obtain ⟨v,hv,cv,xv⟩ := align_code h C ik ij b₀ d hx cx hq cq xq
  obtain ⟨t,k⟩ := J₀.decode hv xv
  obtain ⟨r',hr,xr,b⟩ := J₀.join sacks g k (decode_apart h C d hp hv cp cv a)
  obtain ⟨r,mr,cr⟩ := C.fn.2.2 _ (l.mem _ hr)
  exact ⟨r,mr,⟨mr,.inr (P.on_level C jk d hr cr)⟩,encode h C ik b₀ cr hx cx xr,
    encode_join h C d hp hv hr cp cv cr b⟩

end Presentation
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
