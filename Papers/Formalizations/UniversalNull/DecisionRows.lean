import Formalizations.UniversalNull.ForestSeparation
import Formalizations.UniversalNull.Branch
import QuotientBits

/-! Use the standard positive and negative tables of RowQuotient.name_bits.
A single stronger forest condition decides an entire output prefix,
simultaneously for every input at a given key. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

open RowQuotient

section
variable (M : Structure.{u})
set_predicate Answers_d / answers_m (H K p n) in M :=
  ⟪∀ i ∈ n, RowQuotient.answer_sat_l(H,K,i,p)⟫

set_predicate DecidesRow_d / decidesRow_m (P H K p k n) in M :=
  ⟪∀ x ∈ P, ∀ a, label_sat_l(p,k,x,a) → Answers_d(H,K,a,n)⟫

end

include Z in
theoremₛ decide_finite (hw : M.IsOmega w) (bits : RowQuotient.Bits M w T R H K)
    (hp : M.mem p T) (hn : M.mem n w) :
    ∃ q, M.mem q T ∧ ent q p R ∧ Answers_d M H K q n := by
  obtainₛ U,pu := ⟪𝒫(n)⟫
  obtainₛ W,read := ⟪L ∈ U | ∃ q ∈ T, entry_sat_l(q,p,R) ∧ answers_sat_l(H,K,q,L)⟫
  refine finite_requirements Z hw ⟨n,hn,CantorMass.refl Z n⟩ pu read ?_ ?_
  · exact fun _ empty => ⟨p,hp,bits.refl p hp,fun i h => (empty i h).elim⟩
  rintro A i B _ hi ⟨r,hr,rp,prev⟩ ins
  obtain_dep ⟨q,hq,qr,ans⟩ := bits.decide r hr i ((hw.isOrdinal kp).transitive n hn i hi)
  refine ⟨q,hq,bits.trans q r p hq hr hp qr rp,?_⟩
  intro j hj
  rcases (ins j).mp hj with e | rfl
  · exact (prev j e).imp (bits.down r q hr hq qr j).1 (bits.down r q hr hq qr j).2
  exact ans

theoremₛ generic_decisions (hw : M.IsOmega w) (ord : Cond_order_d M T R T)
    (hb : M.mem b T) (sys : System_d pairs w P X T R b D V)
    (bits : RowQuotient.Bits M w T R H K) (hk : M.mem k w) (hn : M.mem n w)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω) :
    ∃ p, Ω p ∧ DecidesRow_d M P H K p k n := by
  obtainₛ E,read := ⟪q ∈ T | answers_sat_l(H,K,q,n)⟫
  have dense : DenseLabels_d M T R E := by
    intro p hp
    obtain_dep ⟨q,hq,qp,ans⟩ := decide_finite Z hw bits hp hn
    exact ⟨q,hq,(read q).mpr ⟨hq,ans⟩,qp⟩
  obtain_dep ⟨p,gp,front⟩ := generic_front Z hw sys hk ord hb gen dense
  exact ⟨p,gp,fun x hx a pa => ((read a).mp (front x hx a pa)).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
