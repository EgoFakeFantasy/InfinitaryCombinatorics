import Formalizations.UniversalNull.RowPower

/-! Reading and extending a tuple of labels at distinct terminals.
Coordinates not mentioned by the assignment retain their old labels. -/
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
variable {σ : M.Domain}

section
variable (M : Structure.{u})
set_predicate Assigned_d / assigned_m (E σ L g u) in M :=
  ⟪∀ c ∈ E, ∀ i, entry_sat_l(c,i,σ) → ∀ x y,
    entry_sat_l(i,x,g) → entry_sat_l(c,y,u) → entry_sat_l(x,y,L)⟫
set_predicate WriteAt_d / writeAt_m (σ f u i x) in M :=
  ⟪(∃ c, entry_sat_l(c,i,σ) ∧ entry_sat_l(c,x,u)) ∨
    ((¬ ∃ c, entry_sat_l(c,i,σ)) ∧ entry_sat_l(i,x,f))⟫
end

theoremₛ assign_slots (ff : fn f I K) (inj : M.IsSetInjectionFromTo pairs σ E I)
    (fu : fn u E K) :
    ∃ g, fn g I K ∧ (∀ c i x, ent c i σ → ent c x u → ent i x g) ∧
      ∀ i x, ent i x g → WriteAt_d M σ f u i x := by
  obtainₛ g,fg,read := ⟪i ∈ I ↦ x ∈ K | writeAt_sat_l(σ,f,u,i,x)⟫ using pairs
  case total =>
    intro i hi
    by_cases yes : ∃ c, ent c i σ
    · obtain_dep ⟨c,ci⟩ := yes
      obtain_dep ⟨x,_,cx⟩ := fu.2.2 c (inj.1.input_mem_of_pairMember ci)
      exact ⟨x,.inl ⟨c,ci,cx⟩⟩
    obtain_dep ⟨x,_,ix⟩ := ff.2.2 i hi
    exact ⟨x,.inr ⟨yes,ix⟩⟩
  case unique =>
    rintro i _ x y (⟨c,ci,cx⟩|⟨no,ix⟩) (⟨d,di,dy⟩|⟨none,iy⟩)
    · exact fu.1.2 c x y cx (inj.2 d c i di ci ▸ dy)
    · exact (none ⟨c,ci⟩).elim
    · exact (no ⟨d,di⟩).elim
    exact ff.1.2 i x y ix iy
  case bound =>
    rintro _ _ _ (⟨_,_,cx⟩|⟨_,ix⟩)
    · exact fu.output_mem_of_pairMember cx
    exact ff.output_mem_of_pairMember ix
  exact ⟨g,fg,fun c i x ci cx => (read i x).mpr
    ⟨inj.1.output_mem_of_pairMember ci,.inl ⟨c,ci,cx⟩⟩,fun i x ix => ((read i x).mp ix).2⟩

include labels rows in
theoremₛ dense_assignment (ff : fn f I K) (inj : M.IsSetInjectionFromTo pairs σ E I)
    (dense : DenseLabels_d M D V H) :
    ∃ g, fn g I K ∧ RowLe_d M I L g f ∧
      ∃ u, M.mem u D ∧ M.mem u H ∧ Assigned_d M E σ L g u := by
  obtainₛ v,fv,read := ⟪c ∈ E ↦ y ∈ K | ∃ i, entry_sat_l(c,i,σ) ∧ entry_sat_l(i,y,f)⟫ using pairs
  case total =>
    intro c hc
    obtain_dep ⟨i,hi,ci⟩ := inj.1.2.2 c hc
    obtain_dep ⟨y,_,iy⟩ := ff.2.2 i hi
    exact ⟨y,i,ci,iy⟩
  case unique =>
    rintro c _ x y ⟨i,ci,ix⟩ ⟨j,cj,jy⟩
    exact ff.1.2 i x y ix (inj.1.1.2 c j i cj ci ▸ jy)
  case bound => exact fun _ _ _ ⟨_,_,iy⟩ => ff.output_mem_of_pairMember iy
  obtain_dep ⟨u,hu,uh,uv⟩ := dense v ((rows.1 v).mpr fv)
  have fu := (rows.1 u).mp hu
  obtain_dep ⟨g,fg,set,law⟩ := assign_slots Z ff inj fu
  refine ⟨g,fg,?_,u,hu,uh,?_⟩
  · intro i _ x y ix iy
    rcases law i x ix with ⟨c,ci,cx⟩|⟨_,ix⟩
    · have hc := inj.1.input_mem_of_pairMember ci
      exact ((rows.2 u v).mp uv).2.2 c hc x y cx ((read c y).mpr ⟨hc,i,ci,iy⟩)
    exact ff.1.2 i x y ix iy ▸ labels.refl x (ff.output_mem_of_pairMember ix)
  intro c _ i ci x y ix cy
  have eq := fg.1.2 i x y ix (set c i y ci cy)
  subst y
  exact labels.refl x (fg.output_mem_of_pairMember ix)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
