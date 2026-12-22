import Formalizations.UniversalNull.SectionPrices

/-! Uniform choice of conditional payoffs preserving a prescribed list
of mixed prices. Use the maximum principle once for the whole list. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

local_alias "Ext" => extension_l M zf D V D
local_alias "ipair" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
variable (ord : Cond_order_d M D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (reg : Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z) (hw : M.IsOmega w)

def quoted : UnarySchema 8 := { code := closedₛ[quotedLaw_m_freeClosed] quotedLaw_m }

def CanQuote (D V b w B A R o L Q : M.Domain) (order : Cond_order_d M D V D) : Prop :=
  ∀ Ω, ∀ gen : Generic_d M D V D Ω,
    let N := Ext Ω
    ∀ e : M.Domain → N.Domain, Function.Injective e →
      (∀ q y, N.mem y (e q) ↔ ∃ a, M.mem a q ∧ e a = y) →
      (∀ a u, Check_d M b a u → Qval_d M D V D Ω u (e a)) →
      ∀ Γ, (∀ v, N.mem v Γ ↔ ∃ p, Ω p ∧ e p = v) →
      ∃ t, QuotedLaw_d (ipair (preserves_zfc_l order Z gen)) t Γ (e L) (e o) (e R) (e A) (e B) (e w) (e Q)

def QuotedReadings (D V w B A R o L Q T : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω →
    let N := Ext Ω
    ∃ (Z' : N.Models ZFC) (e : M.Domain → N.Domain) (Γ t : N.Domain),
      Function.Injective e ∧ (∀ x v, N.mem v (e x) ↔ ∃ y, M.mem y x ∧ e y = v) ∧
      (∀ v, N.mem v Γ ↔ ∃ p, Ω p ∧ e p = v) ∧
      QuotedLaw_d (ipair Z') t Γ (e L) (e o) (e R) (e A) (e B) (e w) (e Q) ∧
      ReadsAt Z' e w A T Ω t

include ord hb top reg in
theoremₛ quoted_table (can : CanQuote Z D V b w B A R o L Q ord) :
    ∃ T, Table_d M w A B T ∧ QuotedReadings Z D V w B A R o L Q T := by
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf hb o
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨h,ch,nh,_⟩ := zf_check_l M zf hb B
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨q,cq,nq,_⟩ := zf_check_l M zf hb Q
  let ρ : Env M 8 := ⟨Surface.sp_cons g (Surface.sp_cons l (Surface.sp_cons u (Surface.sp_cons r (Surface.sp_cons a (Surface.sp_cons h (Surface.sp_cons k (Surface.sp_cons q (Fin.elim0)))))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases ng.1 (Fin.cases nl (Fin.cases nu (Fin.cases nr (Fin.cases na (Fin.cases nh (Fin.cases nk (Fin.cases nq (fun i => i.elim0))))))))
  obtain_dep ⟨t,nt,_,pick⟩ := maximum_l ord Z quoted ρ names
  obtainₛ E,pw := ⟪w × w⟫ using pairs
  obtainₛ I,pe := ⟪A × E⟫ using pairs
  obtain_dep ⟨T,graph⟩ := truth_in_model Z D V b t I ord hb nt
  refine ⟨T,make_table Z pw pe reg graph,?_⟩
  intro Ω gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper p gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gen gb
  obtain_dep ⟨v,hv⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
  have trace := gname_value_l zf ord gen ng vg e chk
  have nz := preserves_zfc_l ord Z gen
  refine ⟨nz,e,Γ,v,inj,full,trace,?_,graph_reads nz e inj full ?_⟩
  · let η : Env (Ext Ω) 8 := ⟨Surface.sp_cons Γ (Surface.sp_cons (e L) (Surface.sp_cons (e o) (Surface.sp_cons (e R) (Surface.sp_cons (e A) (Surface.sp_cons (e B) (Surface.sp_cons (e w) (Surface.sp_cons (e Q) (Fin.elim0)))))))),fun _ => Γ⟩
    have orig : ∀ i, Qval_d M D V D Ω (ρ.bound i) (η.bound i) :=
      Fin.cases vg (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ cu) (Fin.cases (chk _ _ cr) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ ch) (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ cq) (fun i => i.elim0))))))))
    have erase : quoted.code.erase = quotedLaw_m :=
      Definitional.ClosedFormula.erase_of_open quotedLaw_m quotedLaw_m_freeClosed
    have exist : Formula.satisfies η (.existsE quoted.code.erase) := by
      obtain_dep ⟨d,law⟩ := can Ω gen e inj full chk Γ trace
      apply (Formula.satisfies_exists_iff _ _).mpr
      rw [erase]
      exact ⟨d,(quotedLaw_sat_l (ipair nz) nz.1 (η.push d)).mpr law⟩
    obtain_dep ⟨i,gi,forced⟩ := (forcing_closed_truth_l zf ord gen (.existsE quoted.code.erase)
      quoted.code.closed ρ η orig).mpr exist
    have val : ∀ i, Qval_d M D V D Ω ((ρ.push t).bound i) ((η.push v).bound i) := Fin.cases hv orig
    have ok := (forcing_closed_truth_l zf ord gen quoted.code.erase quoted.code.closed
      (ρ.push t) (η.push v) val).mp ⟨i,gi,(pick i (gen.proper i gi).1 (gen.proper i gi).2).mp forced⟩
    rw [erase] at ok
    exact (quotedLaw_sat_l (ipair nz) nz.1 (η.push v)).mp ok
  obtain_dep ⟨_,_,_,cells⟩ := graph
  intro x W xw
  obtain_dep ⟨_,C,one,hit⟩ := cells x W xw
  apply (hit.value_l zf ord gen gb hv e full chk).trans
  exact ⟨fun ⟨a,ha,h⟩ => (one a).mp ha ▸ h,fun h => ⟨x,(one x).mpr rfl,h⟩⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
