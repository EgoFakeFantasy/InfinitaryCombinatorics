import Formalizations.UniversalNull.LaneCount
import Formalizations.UniversalNull.DiagonalRealization

/-! Finite local rules give both dyadic bounds required by the forced
diagonal action. They can reindex infinitely many coordinates in a piece. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}

theoremₛ local_small (hw : M.IsOmega w) (py : pow P w) (both : Twin_d pairs w P f g)
    (localF : LocalBits_d M w P f) : SmallPre_d pairs w P f := by
  obtain_dep ⟨r,hr,b,hb,copied⟩ := localF
  obtain_dep ⟨a,ha,inv⟩ := both.2.2.2.2 r hr
  obtain_dep ⟨d,hd,bd,ad⟩ := join_nat Z hw hb ha
  have back : Modulus_d M g d r := fun x y u v xy uv xu => inv x y u v xy uv (trim ad xu)
  have law y (hy : M.mem y P) j (hj : M.mem j w) (out : ¬ M.mem j d) :=
    copied y hy j hj (fun h => out (bd j h))
  intro k hk
  have wo := hw.isOrdinal kp
  obtain_dep ⟨l,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs d (wo.mem hk)
  refine ⟨l,ZF.ordinalAddition_mem_omega zf pairs hw hd hk sum,?_⟩
  intro X Y cl pre small
  obtainₛ E,pe := ⟪𝒫(k)⟫
  obtain_dep ⟨Q,pq,i,hi,cost⟩ := small
  obtain_dep ⟨_,j,hj,dec⟩ := cl
  obtain_dep ⟨n,hn,in',jn⟩ := join_nat Z hw hi hj
  obtain_dep ⟨p,hp,mod⟩ := both.2.2.2.1 n hn
  obtain_dep ⟨m,hm,rm,pm⟩ := join_nat Z hw hr hp
  have atN : Decided_d M P X n := fun x hx y hy xy => dec x hx y hy (trim jn xy)
  have ahead : Modulus_d M f m n := fun x y u v xy uv xu => mod x y u v xy uv (trim pm xu)
  have atM : Decided_d M P Y m := by
    intro y hy
    obtain_dep ⟨_,x,hx,yx⟩ := (pre y).mp hy
    exact pre_inside Z both.1 pre yx (atN x hx) ahead
  obtainₛ U,pu := ⟪𝒫(n)⟫
  obtainₛ V,pv := ⟪𝒫(m)⟫
  obtain_dep ⟨A,wa⟩ := words Z n X
  obtain_dep ⟨B,wb⟩ := words Z m Y
  exact ⟨E,pe,start Z hw py hm atM pv wb (copied_upper Z hw py both hd back law hn hm rm
    ahead pre atN hk sum pe pq pu pv wa wb (cost n hn in' U A pu wa))⟩

theoremₛ local_admissible (hw : M.IsOmega w) (py : pow P w) (both : Twin_d pairs w P f g)
    (first : LocalBits_d M w P f) (second : LocalBits_d M w P g) : Admissible_d pairs w P f g :=
  ⟨both,local_small Z hw py both first,local_small Z hw py (swap_twin Z both) second⟩

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate LocalBounds_d / localBounds_m () bound in M using K₀ :=
  ⟪∀ w P f g, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    twin_sat_l(w,P,f,g) → localBits_sat_l(w,P,f) → localBits_sat_l(w,P,g) →
    admissible_sat_l(w,P,f,g)⟫

theoremₛ localBounds_in_model : LocalBounds_d pairs :=
  fun _ _ _ _ hw py both a b => local_admissible Z hw py both a b

def localBounds : Sentence := ⟨localBounds_m,localBounds_m_freeClosed⟩

theoremₛ derives_localBounds : Derives ZFC localBounds := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (localBounds_sat_l I₀ z.1
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (localBounds_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
