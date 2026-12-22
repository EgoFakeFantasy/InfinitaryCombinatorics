import Formalizations.UniversalNull.SlotAssignment

/-! Meet one dense set of the forcing power simultaneously on
every injection of the input indices into the terminal slots. -/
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
variable (labels : Cond_order_d M K L K) (ha : M.mem a K) (great : ∀ t, M.mem t K → ent t a L)
    (rows : RowPower_d pairs E K L D V)

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate PreparedRow_d / preparedRow_m (I K L E D H f A) in M using I₀ :=
  ⟪∃ g, Formula.satisfies_isFunctionFromTo_iff(g,I,K) ∧ rowLe_sat_l(I,L,g,f) ∧
    ∀ σ ∈ A, ∃ u ∈ D, u ∈ H ∧ assigned_sat_l(E,σ,L,g,u)⟫
end

theoremₛ injections (hw : M.IsOmega w) (fe : Finite_d pairs w E) (fi : Finite_d pairs w I) :
    ∃ A, Finite_d pairs w A ∧ ∀ σ, M.mem σ A ↔ M.IsSetInjectionFromTo pairs σ E I := by
  obtainₛ W,ei := ⟪E × I⟫ using pairs
  obtainₛ Q,pq := ⟪𝒫(W)⟫
  have fq := ZF.finite_power_l zf pairs hw (ZF.finite_product_l pairs zf hw fe fi ei) pq
  obtainₛ A,cut := ⟪σ ∈ Q | Formula.satisfies_isInjectionFromTo_iff(σ,E,I)⟫ using pairs
  refine ⟨A,ZF.finite_subset_l pairs zf fq (fun s h => ((cut s).mp h).1),
    fun σ => (cut σ).trans ⟨And.right,?_⟩⟩
  intro inj
  refine ⟨(pq σ).mpr ?_,inj⟩
  intro v hv
  obtain_dep ⟨c,i,vi⟩ := inj.1.1.1 v hv
  have ci : ent c i σ := ⟨v,vi,hv⟩
  exact (ei v).mpr ⟨c,inj.1.input_mem_of_pairMember ci,i,inj.1.output_mem_of_pairMember ci,vi⟩

include labels rows in
theoremₛ row_front (hw : M.IsOmega w) (fe : Finite_d pairs w E) (fi : Finite_d pairs w I)
    (dense : DenseLabels_d M D V H) (ff : fn f I K) :
    ∃ g, fn g I K ∧ RowLe_d M I L g f ∧ ∀ σ, M.IsSetInjectionFromTo pairs σ E I →
      ∃ u, M.mem u D ∧ M.mem u H ∧ Assigned_d M E σ L g u := by
  obtain_dep ⟨A,fa,spec⟩ := injections Z hw fe fi
  obtainₛ Q,pq := ⟪𝒫(A)⟫
  obtainₛ W,read := ⟪B ∈ Q | preparedRow_sat_l(I,K,L,E,D,H,f,B)⟫ using pairs
  suffices got : PreparedRow_d pairs I K L E D H f A by
    obtain_dep ⟨g,fg,gf,ok⟩ := got
    exact ⟨g,fg,gf,fun σ inj => ok σ ((spec σ).mpr inj)⟩
  refine finite_requirements Z hw fa pq read ?_ ?_
  · intro B empty
    refine ⟨f,ff,?_,fun σ h => (empty σ h).elim⟩
    intro i _ x y ix iy
    exact ff.1.2 i x y ix iy ▸ labels.refl x (ff.output_mem_of_pairMember ix)
  rintro B σ C sub hσ ⟨g,fg,gf,prev⟩ ins
  obtain_dep ⟨r,fr,rg,u,hu,uh,assign⟩ := dense_assignment Z labels rows fg ((spec σ).mp hσ) dense
  refine ⟨r,fr,row_trans Z labels ff fg fr rg gf,?_⟩
  intro τ ht
  rcases (ins τ).mp ht with h|rfl
  · obtain_dep ⟨v,hv,vh,av⟩ := prev τ h
    refine ⟨v,hv,vh,?_⟩
    intro c hc i ci x y ix cy
    have hi := ((spec τ).mp (sub τ h)).1.output_mem_of_pairMember ci
    obtain_dep ⟨z,hz,iz⟩ := fg.2.2 i hi
    exact labels.trans x z y (fr.output_mem_of_pairMember ix) hz
      (((rows.1 v).mp hv).output_mem_of_pairMember cy) (rg i hi x z ix iz) (av c hc i ci z y iz cy)
  exact ⟨u,hu,uh,assign⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
