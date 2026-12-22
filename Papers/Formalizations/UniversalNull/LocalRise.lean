import Formalizations.UniversalNull.LocalDifference

/-! An estimate on a directed union uses one member at a time. The same ground charge bounds the masses omitted on the two sides. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput Compression
variable (alg : Cba_d pairs B S z) (ord : Cond_order_d M D R D)
variable {W₂ α₀ β₀ γ₀ α₁ β₁ γ₁ τ₀ τ₁ χ φ Ω : M.Domain}

/-- The old directed sup is tested locally at one accuracy. There is no assumption
of countable additivity of a ground-model charge. -/
def LocalContinuity (w B S z T D R : M.Domain) (nat : M.IsOmega w) : Prop :=
  ∀ I, M.MemberSubset I B → Rising_d M I S → ∀ x, Bsup_d pairs B S I x →
    (∃ y, M.mem y I) → ∀ n : Mesh Z nat, ∀ p, M.mem p D →
    ∃ y, M.mem y I ∧ ∃ q, M.mem q D ∧ ent q p R ∧
      ∀ a, M.mem a D → ent a q R → ∀ σ, ∀ cost : Charge_d pairs w B S z σ,
      PaysMarks_d M w T a σ → ∀ r s, ∀ xr : ent x r σ, ∀ ys : ent y s σ,
        digit (cost.2.1 _ _ xr).1 n ≤ digit (cost.2.1 _ _ ys).1 n + (1+1+1)

include hw in
theoremₛ probe_small (cost : Charge_d pairs w B S z σ) (hd : M.mem d B)
    (dis : Meet_d pairs B S y d z) (join : Join_d pairs B S y d x)
    (xr : ent x r σ) (ys : ent y s σ) (charge : BoundedSum_d pairs w B S z σ f)
    (dt : ent d t f) (n : Mesh Z hw)
    (small : digit (cost.2.1 _ _ xr).1 n ≤ digit (cost.2.1 _ _ ys).1 n + (1+1+1)) :
    digit (charge.2.1 _ _ dt) n ≤ (1+1+1)+(1+1)+1 := by
  obtain_dep ⟨u,_,du⟩ := cost.1.choose_spec.2.2.2 _ hd
  have hu := (cost.2.1 _ _ du).1
  have hs := (cost.2.1 _ _ ys).1
  have bd := sum_error hs hu (cost.2.1 _ _ xr).1 (cost.2.2 _ _ _ _ _ _ ys du xr dis join) n
  refine le_trans ((value_le (charge.2.1 _ _ dt) hu).mp (charge.2.2.2 _ hd _ _ dt du) n) (add_le_add_left ?_ _)
  apply le_of_add_le_add_left (a := digit hs n)
  rw [← add_assoc]
  exact le_trans bd.1 (add_le_add_left small _)

include alg hw ord in
theoremₛ local_rise (cont : LocalContinuity Z w B S z T D R hw)
    (sub : M.MemberSubset I B) (dir : Rising_d M I S) (sup : Bsup_d pairs B S I x)
    (inh : ∃ y, M.mem y I) (all : ∀ y, M.mem y I → LocalEquality_d pairs w B S z T Q D R y) :
    LocalEquality_d pairs w B S z T Q D R x := by
  apply refine_local Z hw ((1+1)+(1+((1+1+1)+(1+1)+1))+(1+1))
  intro n p hp
  obtain_dep ⟨y,hy,q,hq,qp,close⟩ := cont _ sub dir _ sup inh n p hp
  obtain_dep ⟨u,neg⟩ := alg.imp _ _ (sub _ hy) alg.bot_mem
  obtain_dep ⟨d,m⟩ := alg.meet _ _ sup.1 neg.1
  obtain ⟨dis,join⟩ := divide_event Z hw alg.toBoolean_d sup.1 (sub _ hy) neg
    (meet_comm_d pairs (meet_of_le_l pairs alg.order (sub _ hy) sup.1 (sup.2.1 _ hy))) m
  obtain_dep ⟨b,hb,bq,eqy⟩ := all _ hy _ n.mem _ hq
  refine ⟨b,hb,ord.trans _ _ _ hb hq hp bq qp,?_⟩
  intro a ha ab σ f g test r s xr xs
  have cost := test.1
  have pf := test.2.2.1
  have pg := test.2.2.2.1
  obtain_dep ⟨r₀,_,xr₀⟩ := cost.1.choose_spec.2.2.2 _ sup.1
  obtain_dep ⟨s₀,_,ys₀⟩ := cost.1.choose_spec.2.2.2 _ (sub _ hy)
  have small := close _ ha (ord.trans _ _ _ ha hb hq ab bq) _ cost test.2.1 _ _ xr₀ ys₀
  obtain_dep ⟨i,yi⟩ := pf.1 _ (sub _ hy)
  obtain_dep ⟨k,yk⟩ := pg.1 _ (sub _ hy)
  obtain_dep ⟨l,dl⟩ := pf.1 _ m.1
  obtain_dep ⟨j,dj⟩ := pg.1 _ m.1
  have same := (digit_close_iff Z hw (pf.2.1 _ _ yi) (pg.2.1 _ _ yk) n).mp
    (eqy _ ha ab _ _ _ test _ _ yi yk)
  have lhs := sum_error (pf.2.1 _ _ yi) (pf.2.1 _ _ dl) (pf.2.1 _ _ xr)
    (pf.2.2.1 _ _ _ _ _ _ yi dl xr dis join) n
  have rhs := sum_error (pg.2.1 _ _ yk) (pg.2.1 _ _ dj) (pg.2.1 _ _ xs)
    (pg.2.2.1 _ _ _ _ _ _ yk dj xs dis join) n
  refine (lhs.symm.trans (same.add ⟨?_,?_⟩)).trans rhs
  · exact le_trans (probe_small Z hw cost m.1 dis join xr₀ ys₀ pf dl n small)
      (le_add_of_nonneg_left (Mesh.nonneg _))
  exact le_trans (probe_small Z hw cost m.1 dis join xr₀ ys₀ pg dj n small)
    (le_add_of_nonneg_left (Mesh.nonneg _))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
