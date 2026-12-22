import Formalizations.UniversalNull.MergeForest
import Formalizations.UniversalNull.FreshTransport

/-! Glue one moved condition into one terminal of the current forest,
without changing any other terminal of that key. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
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
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}

section
variable (M : Structure.{u})
set_predicate ConstantOn_d / constantOn_m (P k n a p t) in M :=
  ⟪∀ x ∈ P, CantorMass.agree_sat_l(n,a,x) → Forest.label_sat_l(p,k,x,t)⟫
set_predicate RefinesOn_d / refinesOn_m (P R k n a p t) in M :=
  ⟪∀ x ∈ P, CantorMass.agree_sat_l(n,a,x) → ∀ d, Forest.label_sat_l(p,k,x,d) → entry_sat_l(d,t,R)⟫
end

variable (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X T R b D V)
    (src : Cond_order_d M T R T) (great : ∀ t, M.mem t T → ent t b R)
    (fam : Family_d pairs w P X F)
include hw py sys src great fam

theoremₛ arrange_cylinder (hk : M.mem k w) (hl : M.mem l w) (hn : M.mem n w) (hm : M.mem m w)
    (hp : M.mem p D) (hq : M.mem q D)
    (old : ConstantOn_d M P k n a p t) (new : RefinesOn_d M P R l m c q t) :
    ∃ f, M.mem f F ∧ Carries_d pairs w P f k n a l m c ∧
      ∀ q', M.mem q' D → Reindexed_d M w P f q q' →
      ∃ r, M.mem r D ∧ ent r p V ∧ ent r q' V ∧
        ∀ x, M.mem x P → ¬ Agree_d M n a x → ∀ d, Forest.Label_d M p k x d → Forest.Label_d M r k x d := by
  obtain_dep ⟨fp,i,hi,lp⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨_,j,hj,lq⟩ := (sys.2.1 q).mp hq
  obtain_dep ⟨u,hu,ku,lu⟩ := above_two Z hw hk hl
  obtain_dep ⟨v,hv,iv,jv⟩ := join_nat Z hw hi hj
  obtain_dep ⟨N,hN,un,vn⟩ := join_nat Z hw hu hv
  obtain_dep ⟨f,hf,send,off⟩ := fresh_transport Z hw py sys.1 fam hN (un k ku) (un l lu) hn hm a c
  refine ⟨f,hf,send,?_⟩
  intro q' hq' move
  have fq := ((sys.2.1 q').mp hq').1
  have top d (hd : M.mem d w) (inside : M.mem d N) x (hx : M.mem x P)
      (out : d = k → ¬ Agree_d M n a x) : Forest.Label_d M q' d x b := by
    obtain_dep ⟨e,he,ne,dx⟩ := off d inside x hx out
    exact (move d hd x hx e he x hx dx b).mpr
      (lq.1 e he (fun ej => ne (vn e (jv e ej))) x hx)
  have comp d (hd : M.mem d w) x (hx : M.mem x P) i' j'
      (pi : Forest.Label_d M p d x i') (qj : Forest.Label_d M q' d x j') : ent i' j' R ∨ ent j' i' R := by
    by_cases dn : M.mem d N
    · by_cases here : d = k ∧ Agree_d M n a x
      · obtain ⟨eq,ag⟩ := here
        subst d
        obtain_dep ⟨y,hy,yx⟩ := strip Z hw py ag
        obtain_dep ⟨z,hz,yz⟩ := attach Z hw py hm c y
        have xy := send x hx z hz ⟨y,hy,yx,yz⟩
        have jt := new z hz yz.1 j' ((move k hk x hx l hl z hz xy j').mp qj)
        exact .inr (Forest.unique Z fp (old x hx ag) pi ▸ jt)
      have eq := Forest.unique Z fq (top d hd dn x hx (fun e h => here ⟨e,h⟩)) qj
      exact .inl (eq ▸ great i' (label_mem Z fp pi))
    have eq := Forest.unique Z fp (lp.1 d hd (fun di => dn (vn d (iv d di))) x hx) pi
    exact .inr (eq ▸ great j' (label_mem Z fq qj))
  obtain_dep ⟨r,hr,rp,rq,keep⟩ := merge_forest Z hw sys src hp hq' comp
  exact ⟨r,hr,rp,rq,fun x hx no d pd => keep k x d b pd
    (top k hk (un k ku) x hx (fun _ => no)) (great d (label_mem Z fp pd))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
