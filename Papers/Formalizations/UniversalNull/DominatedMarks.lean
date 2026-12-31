import Formalizations.UniversalNull.CutBounds
import Formalizations.UniversalNull.MaskSeparation

/-! A positive reading has a digit above the one-unit rounding error. Its entire truth region must be inside the dominating event. -/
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
open Compression Samples.Disintegration RandomInput
variable (nc : NamedCharge_d M w D R b C L c v)
    (ta : TruthDigits_d M w D R b t A B T)
    (tb : TruthDigits_d M w D R b v C B U) (hy : M.mem y C)
variable (pr : Probability_d pairs w B S z σ) (exh : Exhaustive_d pairs w B S z σ)
    (tests : TestAlgebra_d pairs B S z Q) (neg : NegClosed_d pairs B S z Q) (hd : M.mem d B)
    (bd : ∀ W, M.mem W Q → ∃ r s c, MaskedMoment_d pairs w D R b B S z σ t x W r ∧
      Meet_d pairs B S W d c ∧ ent c s σ ∧ ValueLE_d M r s)

include hw in
theoremₛ large_reading (hr : UnitReal_d pairs w r) (nz : NonzeroValue_d M r) :
    ∃ n k i j, ent n k r ∧ M.mem i k ∧ M.mem j i := by
  obtain ⟨n,_,large⟩ := big_digit (Z := Z) (hw := hw) hr nz (1+1)
  exact ⟨_,_,_,_,digit_entry hr n,(lt_iff _ _).mp (Mesh.step.mpr large),
    (lt_iff _ _).mp (one_pos (Z := Z) (hw := hw))⟩

include hw hx ord reg onto hb top alg nt pr exh tests neg hd bd in
theoremₛ supported_marks :
    ∃ T, TruthDigits_d M w D R b t A B T ∧
      ∀ m, M.mem m w → ∀ k, M.mem k w → ∀ i j, M.mem i k → M.mem j i →
        ∀ X, Mark_d M T x m k X → ent X d S := by
  obtain_dep ⟨J,I,H,F,tr,pan,_,uf,cost⟩ := votes_for_charge Z hw alg.toBoolean_d (charge_of_price Z pr)
  obtain_dep ⟨T,tab,dt⟩ := state_digits Z ord hb top reg nt
  have ta := force_digits Z ord hb top enum onto tab dt nt
  obtain_dep ⟨f,col⟩ := column_exists Z enum onto ord hw reg alg tab hx
    (state_realizations Z ord hb top reg nt dt) pan
  obtain_dep ⟨a,_,da⟩ := pr.1.choose_spec.2.2.2 _ hd
  obtain_dep ⟨g,_,pg,_,_,one,zero⟩ := indicator_price Z hw tr uf cost pr da
  have le : ∀ W, M.mem W Q → ∀ v r s, Meet_d pairs B S W d v → ent v s σ →
      CutMean_d pairs r W f H F J w → ValueLE_d M r s := by
    intro W wq v r s m vs cut
    obtain_dep ⟨u,l,c,mom,mc,cl,ul⟩ := bd W wq
    have eq := moment_on_panel Z hw alg hx ord reg enum onto hb top nt ta (tests.1 _ wq)
      pan col tr uf pr cost mom cut
    obtain rfl := m.unique_l pairs alg.order mc
    obtain rfl := pr.1.choose_spec.2.1.2 _ _ _ vs cl
    obtain_dep ⟨_,pf,mr⟩ := cut
    exact value_trans Z (mean_real Z hw tr pf.1 mr) (real_moment Z mom) (pr.2.1 _ _ vs).1 eq.1 ul hw
  refine ⟨T,ta,?_⟩
  intro m hm k hk i j ik ji X mx
  have xb := mark_mem tab hx hm hk mx
  obtain_dep ⟨l,dl⟩ := alg.imp _ _ hd alg.bot_mem
  obtain_dep ⟨u,lu⟩ := alg.imp _ _ dl.1 alg.bot_mem
  have eq := alg.double_neg _ _ _ hd dl lu
  subst u
  obtain_dep ⟨V,meet⟩ := alg.meet _ _ xb dl.1
  obtain_dep ⟨r,s,cf,cg,rs⟩ := cut_bound_from_tests Z hw tr uf col.1 pg alg pan pr exh cost
    one zero hd tests.1 tests.2.1 neg tests.2.2.1 tests.2.2.2 le meet.1
  let n : Mesh Z hw := ⟨m,hm⟩
  let b' : Mesh Z hw := ⟨k,hk⟩
  have high : (0 : Mesh Z hw) + 1 < b' := by
    apply lt_of_not_ge
    intro low
    rcases mesh_allowance Z hw b' 0 low _ ik with h | e
    · exact Mesh.empty _ h
    exact Mesh.empty _ (e ▸ ji)
  apply (lu.adjoint_l pairs alg.order xb meet).mpr
  have empty : V = z := by
    apply cut_separation Z hw tr uf pg col.1 pr cost meet.1 cg cf rs n
    intro a ha hit
    obtain ⟨L,aL,vl⟩ := hit
    have st := pan.choose_spec.2.2 _ _ aL
    obtain ⟨xl,ll⟩ := (st.2.2.1 _ xb _ dl.1 _ meet).mp vl
    have miss : ¬ Vote_d M F d a := by
      rintro ⟨K,ak,dk⟩
      obtain rfl := pan.choose_spec.2.1.1.2 _ _ _ ak aL
      exact (st.2.2.2 _ hd _ dl).mp ll dk
    rw [zero _ ha miss,term_on_mark Z hw col n b' mx ha ⟨L,aL,xl⟩]
    exact high
  rw [empty]
  exact alg.order.refl _ alg.bot_mem

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
