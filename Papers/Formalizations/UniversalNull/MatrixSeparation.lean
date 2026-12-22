import Formalizations.UniversalNull.MatrixCapture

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
variable {Ω : M.Domain → Prop}

section
variable (M : Structure.{u})

set_predicate BitApart_d / bitApart_m (B R H i j n q) in M :=
  ⟪∀ r ∈ B, entry_sat_l(r,q,R) → (rowBit_sat_l(H,i,n,r) ↔ ¬ rowBit_sat_l(H,j,n,r))⟫

set_predicate MatrixApart_d / matrixApart_m (w c B R H) in M :=
  ⟪∀ i ∈ c, ∀ j ∈ c, ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) → ∀ p ∈ B,
    ∃ q ∈ B, entry_sat_l(q,p,R) ∧ ∃ n ∈ w, BitApart_d(B,R,H,i,j,n,q)⟫
end

variable (ord : Cond_order_d M B R B)
variable (lower : ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
include Z ord in
theoremₛ settle_bit (gen : Generic_d M B R B Ω) (gp : Ω p)
    (low : Lower_d M B R B (fun p => RowBit_d M H i n p)) :
    ∃ q, Ω q ∧ ent q p R ∧ ∀ r, M.mem r B → ent r q R →
      (RowBit_d M H i n r ↔ ∃ v, Ω v ∧ RowBit_d M H i n v) := by
  obtainₛ A,read := ⟪q ∈ B | rowBit_sat_l(H,i,n,q) ∨
    ∀ r ∈ B, entry_sat_l(r,q,R) → ¬rowBit_sat_l(H,i,n,r)⟫
  obtain_dep ⟨q,gq,hq⟩ := gen.meets p gp A (by
    intro v hv
    by_cases yes : ∃ r, M.mem r B ∧ ent r v R ∧ RowBit_d M H i n r
    · obtain_dep ⟨r,hr,rv,a⟩ := yes
      exact ⟨r,⟨hr,fun eq => KP.mem_irrefl_d kp B (eq ▸ hr),rv⟩,(read _).mpr ⟨hr,.inl a⟩⟩
    exact ⟨v,below_refl_l ord hv.1 hv.2.1,(read _).mpr ⟨hv.1,.inr fun r hr rv a =>
      yes ⟨r,hr,rv,a⟩⟩⟩)
  obtain_dep ⟨t,gt,tp,tq⟩ := gen.directed p q gp gq
  refine ⟨t,gt,tp,?_⟩
  intro r hr rt
  have rq := ord.trans r t q hr (gen.proper t gt).1 (gen.proper q gq).1 rt tq
  rcases ((read q).mp hq).2 with y|no
  · exact iff_of_true (low q r (gen.proper q gq).1 ⟨hr,fun eq => KP.mem_irrefl_d kp B (eq ▸ hr),rq⟩ y)
      ⟨q,gq,y⟩
  refine iff_of_false (no _ hr rq) ?_
  rintro ⟨v,gv,a⟩
  obtain_dep ⟨u,gu,uq,uv⟩ := gen.directed q v gq gv
  exact no _ (gen.proper u gu).1 uq (low v u (gen.proper v gv).1
    ⟨(gen.proper _ gu).1,(gen.proper _ gu).2,uv⟩ a)

include Z ord lower in
theoremₛ matrix_apart (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (diff : ∀ Ω, Generic_d M B R B Ω → ∀ i, M.mem i c → ∀ j, M.mem j c →
      (∀ n, M.mem n w → ((∃ p, Ω p ∧ RowBit_d M H i n p) ↔ ∃ p, Ω p ∧ RowBit_d M H j n p)) → i = j) :
    MatrixApart_d M w c B R H := by
  intro i hi j hj ne p hp
  obtain_dep ⟨Ω,gen,gp⟩ := internal_generic_l ord enum onto hp (fun eq => KP.mem_irrefl_d kp B (eq ▸ hp))
  apply Classical.byContradiction
  intro miss
  apply ne (diff Ω gen i hi j hj ?_)
  intro n hn
  obtain_dep ⟨q,gq,qp,one⟩ := settle_bit Z ord gen gp (lower i hi n hn)
  obtain_dep ⟨r,gr,rq,two⟩ := settle_bit Z ord gen gq (lower j hj n hn)
  have hr := (gen.proper r gr).1
  have hq := (gen.proper q gq).1
  apply Classical.byContradiction
  intro bad
  apply miss ⟨r,hr,ord.trans r q p hr hq hp rq qp,n,hn,?_⟩
  intro v hv vr
  rw [one v hv (ord.trans v r q hv hr hq vr rq),two v hv vr]
  exact ⟨fun a b => bad (iff_of_true a b),fun b => Classical.byContradiction
    fun a => bad (iff_of_false a b)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
