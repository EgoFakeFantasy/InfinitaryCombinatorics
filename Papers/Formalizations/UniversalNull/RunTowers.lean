import Formalizations.UniversalNull.RunClosure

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
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)
variable (nodes : ∀ s, M.mem s T ↔ LegalRun_d pairs k X L s ∧ ∃ x, LastMove_d M s x)
    (rel : ∀ t s, ent t s V ↔ M.mem t T ∧ M.mem s T ∧ M.MemberSubset s t)
    (law : ∀ s i, ent s i F ↔ M.mem s T ∧ ∃ x, LastMove_d M s x ∧ ent x i R)

variable (pr : fn R X I) (self : ∀ e, M.mem e I → ent e e Δ)
    (lower : ∀ s x e, LegalRun_d pairs k X L s → ent s x L → ent x e R →
      ∀ j y g, ent j y s → ent y g R → ent e g Δ)
    (start : ∀ s, (∀ p, ¬ M.mem p s) → ∀ e, M.mem e I → ∃ x, ent s x L ∧ ent x e R)
    (step : ∀ s x e g, LegalRun_d pairs k X L s → LastMove_d M s x → ent x e R →
      M.mem g I → ent g e Δ → ∃ y, ent s y L ∧ ent y g R)
    (limit : ∀ θ s, M.mem θ k → M.IsLimitOrdinal θ → fn s θ X → LegalRun_d pairs k X L s →
      ∃ x, M.mem x X ∧ ent s x L)

include reg nodes rel law pr self lower in
theoremₛ last_projects (te : ent t e F) (sg : ent s g F) (ts : ent t s V) : ent e g Δ := by
  obtain_dep ⟨ht,x,⟨i,ix,hi⟩,xe⟩ := (law _ _).mp te
  obtain_dep ⟨_,y,⟨j,jy,_⟩,yg⟩ := (law _ _).mp sg
  have jy' := run_inclusion ((rel _ _).mp ts).2.2 jy
  have rt := ((nodes _).mp ht).1
  obtain_dep ⟨θ,hθ,ft⟩ := rt.1
  rcases (reg.1.1.mem hθ).compare_eq_l Z.1 (ft.input_mem_of_pairMember ix)
      (ft.input_mem_of_pairMember jy') with rfl | ij | ji
  · obtain rfl := ft.1.2 _ _ _ ix jy'
    obtain rfl := pr.1.2 _ _ _ xe yg
    exact self _ (pr.output_mem_of_pairMember xe)
  · exact (hi _ _ jy' ij).elim
  obtain_dep ⟨h,sub,fh,rh,hx⟩ := run_before Z reg rt ix
  exact lower _ _ _ rh hx xe _ _ _ (run_agree Z fh ft sub ji jy') yg

include reg ak pr self lower start step limit in
theoremₛ towers_of_runs : TowersOn_d pairs a I Δ := by
  obtain_dep ⟨T,V,F,ord,ff,nodes,rel,law⟩ := run_tree Z reg L pr
  obtain_dep ⟨s,empty,r⟩ := empty_run Z reg X L
  intro i hi
  obtain_dep ⟨x,sx,xi⟩ := start _ empty _ hi
  obtain_dep ⟨u,ru,ex,_⟩ := run_append Z reg r (pr.input_mem_of_pairMember xi) sx
  have hu := (nodes u).mpr ⟨ru,x,ex⟩
  refine ⟨T,V,F,u,ord,ff,(law _ _).mpr ⟨hu,x,ex,xi⟩,
    run_tree_closed Z reg ak nodes rel hu limit,?_,?_⟩
  · exact fun _ _ _ _ te sg ts => last_projects Z reg nodes rel law pr self lower te sg ts
  intro m e g me hg ge
  obtain_dep ⟨hm,y,ey,ye⟩ := (law _ _).mp me
  have rm := ((nodes _).mp hm).1
  obtain_dep ⟨z,mz,zg⟩ := step _ _ _ _ rm ey ye hg ge
  obtain_dep ⟨n,rn,ez,mn⟩ := run_append Z reg rm (pr.input_mem_of_pairMember zg) mz
  have hn := (nodes n).mpr ⟨rn,z,ez⟩
  exact ⟨n,hn,(law _ _).mpr ⟨hn,z,ez,zg⟩,(rel _ _).mpr ⟨hn,hm,mn⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
