import Formalizations.UniversalNull.CrossMarks
import Formalizations.UniversalNull.AccurateColumns

/-! A masked random price has the restricted mean on any representing panel. Only the finitely many relevant votes are realized in each generic. -/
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
variable (mask : NameMask_d M D R b t v W x y) (wb : M.mem W B)
    (pan : Panel_d pairs B S z J F) (col : Column_d pairs w J F T x f)
    (row : Column_d pairs w J F U y g)
    (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pr : Probability_d pairs w B S z σ)
    (cost : ∀ x r s, ent x r σ → Limit_d pairs w H F x s → ValueEq_d M r s)

include hx hy alg ord reg onto hb top nt nc ta tb mask wb pan col row in
theoremₛ masked_vote (hj : M.mem j J) :
    (Samples.Vote_d M F W j → ValueEq_d M (atVoter Z col.1 hj) (atVoter Z row.1 hj)) ∧
    (¬ Samples.Vote_d M F W j → ¬ NonzeroValue_d M (atVoter Z row.1 hj)) := by
  obtain_dep ⟨V,_,jv⟩ := pan.choose_spec.2.1.2.2 _ hj
  have st := pan.choose_spec.2.2 _ _ jv
  have first := reading_at Z col hj jv
  have last := reading_at Z row hj jv
  have op : OrderedOpens_d M S z := ⟨reg.2.1,fun _ _ e => ((reg.2.2 _ _).mp e).2.2⟩
  constructor
  · intro yes
    have wv := (vote_at Z pan jv W).mp yes
    have near n i k (ni : ent n i (atVoter Z col.1 hj)) (nk : ent n k (atVoter Z row.1 hj)) :
        (∀ a, M.mem a i → M.mem a k ∨ a = k) ∧ (∀ a, M.mem a k → M.mem a i ∨ a = i) := by
      have hn := first.1.1.input_mem_of_pairMember ni
      have hi := first.1.1.output_mem_of_pairMember ni
      have hk := last.1.1.output_mem_of_pairMember nk
      obtain ⟨X,xv,mx⟩ := (first.2 _ hn _ hi).mp ni
      obtain ⟨Y,yv,my⟩ := (last.2 _ hn _ hk).mp nk
      obtain ⟨p,pw,px,py⟩ := three_open_votes Z op st wv xv yv
      have hp := ((reg.1 W).mp wb).1 _ pw
      obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2
      obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp.1))
      obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
      obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Γ) nc.1
      obtain_dep ⟨r,xr,mi⟩ := (read_true_digit Z ord gs hb top ta e chk inj all vu hx hn hi mx).mpr
        ⟨p,gp,px⟩
      obtain_dep ⟨s,ys,mk⟩ := (read_true_digit Z ord gs hb top tb e chk inj all va hy hn hk my).mpr
        ⟨p,gp,py⟩
      have eq := (name_mask_read Z ord hb top mask gs e chk inj all vu va xr ys).1 ⟨p,gp,pw⟩
      exact ⟨fun _ h => (eq.1 _ _ _ mi mk _ ((image_member_l e inj all).mpr h)).imp
        (image_member_l e inj all).mp (fun h => inj h),
        fun _ h => (eq.2 _ _ _ mk mi _ ((image_member_l e inj all).mpr h)).imp
          (image_member_l e inj all).mp (fun h => inj h)⟩
    exact ⟨fun _ _ _ c d => (near _ _ _ c d).1,fun _ _ _ d c => (near _ _ _ c d).2⟩
  rintro no ⟨n,k,nk,i,ik⟩
  obtain_dep ⟨N,neg⟩ := alg.imp _ _ wb alg.bot_mem
  have nv := (st.2.2.2 _ wb _ neg).mpr (fun h => no ((vote_at Z pan jv _).mpr h))
  have hn := last.1.1.input_mem_of_pairMember nk
  have hk := last.1.1.output_mem_of_pairMember nk
  obtain ⟨Y,yv,my⟩ := (last.2 _ hn _ hk).mp nk
  obtain ⟨p,pn,py,_⟩ := three_open_votes Z op st nv yv yv
  have hp := ((reg.1 _).mp neg.1).1 _ pn
  obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp.1))
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := D) (U := Γ) nc.1
  obtain_dep ⟨r,_,xr⟩ := (read_charge Z ord gs hb top e chk nt vu).1.choose_spec.2.2.2 _
    ((image_member_l e inj all).mpr hx)
  obtain_dep ⟨s,ys,mk⟩ := (read_true_digit Z ord gs hb top tb e chk inj all va hy hn hk my).mpr
    ⟨p,gp,py⟩
  refine (name_mask_read Z ord hb top mask gs e chk inj all vu va xr ys).2 ?_
    ⟨_,_,mk,_,(image_member_l e inj all).mpr ik⟩
  rintro ⟨q,gq,qw⟩
  have anti := (ropen_neg_values_l zf ord reg.1 reg.2.2 alg.toBoolean_d reg.2.1 wb neg p).mp pn
  obtain_dep ⟨d,gd,dp,dq⟩ := gs.directed _ _ gp gq
  have hd := gs.proper _ gd
  exact anti.2.2 d ⟨hd.1,hd.2,dp⟩
    (((reg.1 _).mp wb).2.1 _ _ (gs.proper _ gq).1 ⟨hd.1,hd.2,dq⟩ qw)

include hw hx hy alg ord reg onto hb top nt nc ta tb mask wb pan col row tr ultra in
theoremₛ masked_mean (cut : CutMean_d pairs r W f H F J w) (ms : Mean_d pairs w H g s) :
    ValueEq_d M r s := by
  obtain_dep ⟨h,prof,mr⟩ := cut
  apply mean_eq Z hw tr ultra prof.1 row.1 mr ms
  intro j hj
  have rd := masked_vote Z alg hx ord reg enum onto hb top nt nc ta tb hy mask wb pan col row hj
  have ch := prof.2 _ hj _ (voter_entry Z prof.1 hj)
  by_cases yes : Samples.Vote_d M F W j
  · have eq : atVoter Z prof.1 hj = atVoter Z col.1 hj := (col.1 j hj).choose_spec.2.2 _ (ch.1 yes)
    rw [eq]
    exact rd.1 yes
  exact ⟨Laws.lower_zero Z hw (voter_real Z prof.1 hj) (voter_real Z row.1 hj) (ch.2 yes),
    Laws.lower_zero Z hw (voter_real Z row.1 hj) (voter_real Z prof.1 hj) (rd.2 yes)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
