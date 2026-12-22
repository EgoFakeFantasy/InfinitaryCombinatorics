import Formalizations.UniversalNull.MappedMarks
import Formalizations.UniversalNull.CheckedMoment
import Formalizations.UniversalNull.SampleExtension
import Formalizations.UniversalNull.CheckedBoolean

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
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth BooleanZF
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M D R D)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (reg : Forest.Regular_d M D R B S z) (alg : Cba_d pairs B S z)
    (nt : NamedCharge_d M w D R b A E o t)
    (truth : TruthDigits_d M w D R b t A B T)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "bt" => (im).mpr hb
local_alias "high" => checked_roof Z Z' ι inj full top
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

open Samples.Mesh RandomInput
variable {K' H' J' I' F' G' N' f' s' : N₁.Domain}
    (nat : N₁.IsOmega (ι w))

    (pr : Probability_d pairs w B S z σ) (hx : M.mem x A)
    {B' S' z' τ' h' : N₁.Domain}
    (pr' : Probability_d tar (ι w) B' S' z' τ')
    (inc : Bh_d tar (ι B) (ι S) (ι z) B' S' z' h') (marg : Marginal_d N₁ h' (ι σ) τ')
    (pan : Panel_d tar B' S' z' J' F')
    (tr : Trials_d tar (ι w) J' I' N') (ultra : FilterZF.Maximal_d (ℳ := N₁) I' N')
    (law : ∀ x r s, Entry_d N₁ x r τ' → Limit_d tar (ι w) N' F' x s → ValueEq_d N₁ r s)
    (enum : Nat → M.Domain) (surj : Function.Surjective enum)

include hw in
theoremₛ projected_cost (pr : Charge_d pairs w B S z σ) (pr' : Charge_d pairs w C V o τ)
    (inc : Bh_d pairs B S z C V o h) (marg : Marginal_d M h σ τ)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (lift : ∀ j, M.mem j J → ∀ X Y, ent X Y h →
      (Samples.Vote_d M F X j ↔ Samples.Vote_d M G Y j))
    (law : ∀ x r s, ent x r τ → Limit_d pairs w H G x s → ValueEq_d M r s) :
    ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s := by
  intro x r s xr lim
  obtain_dep ⟨y,hy,xy⟩ := inc.function.2.2 _ (pr.1.choose_spec.2.input_mem_of_pairMember xr)
  obtain_dep ⟨d,_,yd⟩ := pr'.1.choose_spec.2.2.2 _ hy
  obtain_dep ⟨_,_,_,fg,read⟩ := limits_exist Z hw ultra C G
  obtain_dep ⟨a,_,ya⟩ := fg.2.2 _ hy
  have eq := same_limit Z hw tr ultra lim (read _ _ ya) (fun _ hj => lift _ hj _ _ xy)
  rw [eq]
  exact eq_chain Z hw (pr.2.1 _ _ xr).1 (pr'.2.1 _ _ yd).1
    (real_limit Z hw tr ultra (read _ _ ya)) (marg _ _ _ _ xy xr yd) (law _ _ _ yd (read _ _ ya))

include Z Z' inj full hw ord hb top reg alg nt truth onto nat pr hx pr' inc marg pan tr ultra law surj in
theoremₛ mapped_moment :
    ∃ U f, Pricing.Table_d N₁ (ι w) (ι A) B' U ∧ Column_d tar (ι w) J' F' U (ι x) f ∧
      (∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y W, Mark_d M T x n k Y →
        Entry_d N₁ (ι Y) W h' → Mark_d N₁ U (ι x) (ι n) (ι k) W) ∧
      ∀ W, M.mem W B → ∀ Y, Entry_d N₁ (ι W) Y h' → ∀ r, MaskedMoment_d pairs w D R b B S z σ t x W r →
        ∀ s, CutMean_d tar s Y f N' F' J' (ι w) → ValueEq_d N₁ s (ι r) := by
  obtain_dep ⟨K,H,z₀,fam,em,rel,ba⟩ := ropen_completion_l (ZFC.models_zf_l Z') ordN
  have ez : z₀ = ι z := Z'.1.eq_of_same_members _ _ (fun y =>
    iff_of_false (em y) (fun h => by
      obtain ⟨v,hv,_⟩ := (full _ _).mp h
      exact reg.2.1 _ hv))
  subst z₀
  have ro : Forest.Regular_d N₁ (ι D) (ι R) K H (ι z) := ⟨fam,em,rel⟩
  have old := (boolean_iff Z').mp (transfer_finite_boolean Z Z' ι inj full alg)
  obtain_dep ⟨G,proj,pass⟩ := project_panel_finite Z' pan old inc
  have cost := projected_cost Z' nat (transfer_charge Z Z' ι inj full hw (charge_of_price Z pr))
    (charge_of_price Z' pr') inc marg tr ultra pass law
  obtain_dep ⟨l,li,id,_⟩ := open_inclusion Z Z' ι inj full ord reg alg ro ba
  obtain_dep ⟨P,panel,keep⟩ := Samples.extend_panel Z' nat ((boolean_iff Z').mpr old).1
    ((boolean_iff Z').mpr ba.toBoolean_d).1 li proj
  have lift := fun j hj Y hy => keep _ _ (id Y hy) j hj
  have ns := checked_state Z hw Z' ι inj full ord hb top nt seq onto
  have ta := checked_truth Z hw Z' ι inj full ord hb top reg nt truth seq onto ro
  have real := truth_realizations Z' ordN ro bt high ta ns
  obtain_dep ⟨f,col⟩ := column_exists Z' seq onto ordN nat ro ba ta.1 ((im).mpr hx) real panel
  have tab : Pricing.Table_d N₁ (ι w) (ι A) (ι B) (ι T) := by
    intro a ha n hn k hk
    obtain ⟨a,ha₀,rfl⟩ := (full _ _).mp ha
    obtain ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
    obtain ⟨k,hk₀,rfl⟩ := (full _ _).mp hk
    obtain ⟨Y,hy,m,one⟩ := truth.1 _ ha₀ _ hn₀ _ hk₀
    refine ⟨ι Y,(im).mpr hy,(checked_mark Z Z' ι inj full).mpr ⟨Y,m,rfl⟩,?_⟩
    intro W other
    obtain ⟨V,mv,rfl⟩ := (checked_mark Z Z' ι inj full).mp other
    exact congrArg ι (one _ mv)
  obtain_dep ⟨U,tb,rule⟩ := mapped_marks Z' tab inc.function
  have small := fun a ha n hn k hk Y m => mark_mem tab (x := a) ha (n := n) hn (k := k) hk (Y := Y) m
  have cf := restrict_column Z' small panel proj lift ((im).mpr hx) col
  refine ⟨U,f,tb,mapped_column Z' tab inc.function rule proj pan pass ((im).mpr hx) cf,?_,?_⟩
  · intro n hn k hk Y W m yw
    exact (rule _ ((im).mpr hx) _ ((im).mpr hn) _ ((im).mpr hk) _).mpr
      ⟨ι Y,(checked_mark Z Z' ι inj full).mpr ⟨Y,m,rfl⟩,yw⟩
  intro W wb Y wy r mom s cut
  apply checked_moment Z hw Z' ι inj full ord hb top reg alg nt truth seq onto nat ro ba panel proj
    lift tr ultra pr cost hx col wb mom _ enum surj
  exact map_cut_mean Z' cut (fun j hj => (pass _ hj _ _ wy).symm.trans (lift _ hj _ ((im).mpr wb)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
