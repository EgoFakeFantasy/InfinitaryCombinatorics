import Formalizations.UniversalNull.AccurateColumns

/-! Ground approximation data for each directed join and precision. Only the local estimates, not completeness of the old algebra, are transported. -/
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
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Samples.Pricing
open RandomInput Compression
variable (truth : TruthDigits_d M w D R b t A B T)
    (ct : ContinuousName Z ord w b A E t)
    (sub : M.MemberSubset I A) (dir : Rising_d M I E)
    (sup : Bsup_d pairs A E I x) (inh : ∃ y, M.mem y I)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate DirectedApproximation_d / directedApproximation_m (w D B S A E T) in M using Λ :=
  ⟪∀ I, I ⊆ A → rising_sat_l(I,E) → (∃ y, y ∈ I) →
    ∀ x, BooleanZF.bsup_sat_l(A,E,I,x) → ∀ m ∈ w, ∃ J, J ⊆ B ∧ rising_sat_l(J,S) ∧
      BooleanZF.bsup_sat_l(B,S,J,D) ∧ (∃ U, U ∈ J) ∧
      ∀ U ∈ J, ∃ y ∈ I, accurateBelow_sat_l(w,B,T,x,y,m,U)⟫

include hw ord reg onto hb top alg ba nt truth ct in
theoremₛ directed_approximation : DirectedApproximation_d pairs w D B S A E T := by
  rintro I ia ri ⟨y,yi⟩ x sx m hm
  have dense := fun p (hp : M.mem p D) =>
    accurate_density Z hw alg ord reg enum onto hb top ba nt truth ct ia ri sx ⟨y,yi⟩ hm hp
  obtain_dep ⟨J,jb,rj,sj,read⟩ := accurate_family Z alg ord reg ba ia ri dense
  have nonempty : ∃ U, M.mem U J := by
    by_contra no
    have dz := sj.2.2 z alg.bot_mem (fun u h => (no ⟨u,h⟩).elim)
    exact reg.2.1 _ (((reg.2.2 _ _).mp dz).2.2 b hb)
  obtain_dep ⟨U,hU⟩ := nonempty
  refine ⟨J,jb,rj,sj,⟨U,hU⟩,?_⟩
  intro V hv
  obtain_dep ⟨a,ai,tail⟩ := read V hv
  exact ⟨a,ai,tail a ai (ba.order.refl _ (ia _ ai))⟩

variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "im" => image_member_l ι inj all

include Z Z' inj all in
theoremₛ checked_accuracy (acc : AccurateBelow_d M w B T x y m U) :
    AccurateBelow_d N₀ (ι w) (ι B) (ι T) (ι x) (ι y) (ι m) (ι U) := by
  rintro k hk l hl X hx Y hy mx my ⟨p,pu,px,py⟩
  obtain_dep ⟨i,hi,rfl⟩ := (all _ _).mp hk
  obtain_dep ⟨j,hj,rfl⟩ := (all _ _).mp hl
  obtain_dep ⟨W,mw,rfl⟩ := (checked_mark Z Z' ι inj all).mp mx
  obtain_dep ⟨V,mv,rfl⟩ := (checked_mark Z Z' ι inj all).mp my
  obtain_dep ⟨q,qu,rfl⟩ := (all _ _).mp pu
  obtain_dep ⟨a,ha,le,le'⟩ := acc _ hi _ hj _ ((im).mp hx) _ ((im).mp hy) mw mv
    ⟨q,qu,(im).mp px,(im).mp py⟩
  refine ⟨ι a,(im).mpr ha,?_,?_⟩
  · intro b hb
    obtain ⟨d,hd,rfl⟩ := (all _ _).mp hb
    exact (le d hd).imp (im).mpr (congrArg ι)
  intro b hb
  obtain ⟨d,hd,rfl⟩ := (all _ _).mp hb
  exact (le' d hd).imp (im).mpr (congrArg ι)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
