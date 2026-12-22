import Formalizations.UniversalNull.Reopening

/-! The same ground data work in every extension by an arbitrary forcing with a largest condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion YesMetaZFC.SetTheory.InnerModel

open Samples Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh RandomInput
variable (ord : Cond_order_d M B R B)
variable (step : Two_step_d M B R B b A T W C S) (big : Cond_order_d M C S C)
    (reg : Forest.Regular_d M C S D V z) (alg : BooleanZF.Cba_d pairs D V z)
    (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
variable (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Λ k₀ l₀ G₀ h₀ Q₀ Δ d₁ s₂ b₂ : M.Domain}
    (book : ClosedBook_d M w P Λ)
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck₀ : Check_d M b w k₀) (cl₀ : Check_d M b Λ l₀)
    (tab : CoreTable_d pairs w P N I B R b k₀ t l₀ C G₀)
    (ff₀ : fn h₀ I D)
    (map₀ : ∀ a Y, ent a Y h₀ ↔ M.mem a I ∧ EventClosure_d M C S G₀ a Y)
    (ba : BooleanZF.Cba_d pairs K H z)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q₀ X)
    (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (enum : Nat → M.Domain) (surj : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

variable (M : Structure.{u}) in
set_predicate Persists_d / persists_m (w K H z D V F I J h g Λ Δ X E S b) in M :=
  ⟪∃ u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁ u₁₂ u₁₃,
    check_sat_l(b,w,u₀) ∧ check_sat_l(b,K,u₁) ∧ check_sat_l(b,H,u₂) ∧
    check_sat_l(b,z,u₃) ∧ check_sat_l(b,D,u₄) ∧ check_sat_l(b,V,u₅) ∧
    check_sat_l(b,F,u₆) ∧ check_sat_l(b,I,u₇) ∧ check_sat_l(b,J,u₈) ∧
    check_sat_l(b,h,u₉) ∧ check_sat_l(b,g,u₁₀) ∧ check_sat_l(b,Λ,u₁₁) ∧
    check_sat_l(b,Δ,u₁₂) ∧ check_sat_l(b,X,u₁₃) ∧ force_all_anchor_sat_l[⟨reopening_m,reopening_m_freeClosed⟩]
      (rowₛ[u₀,u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉,u₁₀,u₁₁,u₁₂,u₁₃],E,S,E)⟫

include Z hw py ord step big reg alg top names pr coord base emb book rand old ck₀ cl₀ tab ff₀ map₀
  ba table ground data surj in
theoremₛ force_reopening (code : MaskBook_d pairs w P N I Δ)
    (od : Cond_order_d M d₁ s₂ d₁) (hb : M.mem b₂ d₁) (up : ∀ p, M.mem p d₁ → ent p b₂ s₂) :
    Persists_d M w K H z D V F I J h₀ g Λ Δ X d₁ s₂ b₂ := by
  obtain_dep ⟨u₀,ch0,nm0,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨u₁,ch1,nm1,_⟩ := zf_check_l M zf hb K
  obtain_dep ⟨u₂,ch2,nm2,_⟩ := zf_check_l M zf hb H
  obtain_dep ⟨u₃,ch3,nm3,_⟩ := zf_check_l M zf hb z
  obtain_dep ⟨u₄,ch4,nm4,_⟩ := zf_check_l M zf hb D
  obtain_dep ⟨u₅,ch5,nm5,_⟩ := zf_check_l M zf hb V
  obtain_dep ⟨u₆,ch6,nm6,_⟩ := zf_check_l M zf hb F
  obtain_dep ⟨u₇,ch7,nm7,_⟩ := zf_check_l M zf hb I
  obtain_dep ⟨u₈,ch8,nm8,_⟩ := zf_check_l M zf hb J
  obtain_dep ⟨u₉,ch9,nm9,_⟩ := zf_check_l M zf hb h₀
  obtain_dep ⟨u₁₀,ch10,nm10,_⟩ := zf_check_l M zf hb g
  obtain_dep ⟨u₁₁,ch11,nm11,_⟩ := zf_check_l M zf hb Λ
  obtain_dep ⟨u₁₂,ch12,nm12,_⟩ := zf_check_l M zf hb Δ
  obtain_dep ⟨u₁₃,ch13,nm13,_⟩ := zf_check_l M zf hb X
  refine ⟨u₀,u₁,u₂,u₃,u₄,u₅,u₆,u₇,u₈,u₉,u₁₀,u₁₁,u₁₂,u₁₃,ch0,ch1,ch2,ch3,ch4,ch5,ch6,ch7,ch8,ch9,ch10,ch11,ch12,ch13,?_⟩
  let ρ : Env M 14 := ⟨Surface.sp_cons u₀ (Surface.sp_cons u₁ (Surface.sp_cons u₂ (Surface.sp_cons u₃ (Surface.sp_cons u₄ (Surface.sp_cons u₅ (Surface.sp_cons u₆ (Surface.sp_cons u₇ (Surface.sp_cons u₈ (Surface.sp_cons u₉ (Surface.sp_cons u₁₀ (Surface.sp_cons u₁₁ (Surface.sp_cons u₁₂ (Surface.sp_cons u₁₃ (Fin.elim0)))))))))))))),fun _ => d₁⟩
  have named : ∀ i, Name_d M d₁ (ρ.bound i) := Fin.cases nm0 (Fin.cases nm1 (Fin.cases nm2 (Fin.cases nm3 (Fin.cases nm4 (Fin.cases nm5 (Fin.cases nm6 (Fin.cases nm7 (Fin.cases nm8 (Fin.cases nm9 (Fin.cases nm10 (Fin.cases nm11 (Fin.cases nm12 (Fin.cases nm13 (fun i => i.elim0))))))))))))))
  intro p hp ne
  apply forces_countable_l od zf enum surj reopening_m reopening_m_freeClosed ρ named hp ne
  intro Ω gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (up _ hp))
  obtain_dep ⟨seq,onto⟩ := extension_countable_l zf (B := d₁) (R := s₂) (z := d₁) (G := Ω) enum surj
  have zz := preserves_zfc_l od Z gs
  apply (reopening_sat_l (ip zz) zz.1 (ZFC.models_zf_l zz) η).mpr
  change Reopening_d (ip zz) (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) (η.bound 5) (η.bound 6) (η.bound 7) (η.bound 8) (η.bound 9) (η.bound 10) (η.bound 11) (η.bound 12) (η.bound 13)
  have eq0 : η.bound 0 = e w := qval_unique_l (val 0) (chk _ _ ch0)
  have eq1 : η.bound 1 = e K := qval_unique_l (val 1) (chk _ _ ch1)
  have eq2 : η.bound 2 = e H := qval_unique_l (val 2) (chk _ _ ch2)
  have eq3 : η.bound 3 = e z := qval_unique_l (val 3) (chk _ _ ch3)
  have eq4 : η.bound 4 = e D := qval_unique_l (val 4) (chk _ _ ch4)
  have eq5 : η.bound 5 = e V := qval_unique_l (val 5) (chk _ _ ch5)
  have eq6 : η.bound 6 = e F := qval_unique_l (val 6) (chk _ _ ch6)
  have eq7 : η.bound 7 = e I := qval_unique_l (val 7) (chk _ _ ch7)
  have eq8 : η.bound 8 = e J := qval_unique_l (val 8) (chk _ _ ch8)
  have eq9 : η.bound 9 = e h₀ := qval_unique_l (val 9) (chk _ _ ch9)
  have eq10 : η.bound 10 = e g := qval_unique_l (val 10) (chk _ _ ch10)
  have eq11 : η.bound 11 = e Λ := qval_unique_l (val 11) (chk _ _ ch11)
  have eq12 : η.bound 12 = e Δ := qval_unique_l (val 12) (chk _ _ ch12)
  have eq13 : η.bound 13 = e X := qval_unique_l (val 13) (chk _ _ ch13)
  rw [eq0,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8,eq9,eq10,eq11,eq12,eq13]
  exact reopening Z hw py zz e inj full ord step big reg alg top names seq onto pr coord base emb
    book rand old ck₀ cl₀ tab ff₀ map₀ ba table ground data enum surj code

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
