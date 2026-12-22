import Formalizations.UniversalNull.MonotoneField

/-! Boolean monotone class argument. Test both a meet and the meet of the complement, using joins for the latter at increasing limits. -/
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
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S
variable (dy : BooleanDynkin_d pairs B S z P) (ha : M.mem a B)
local_alias "cupB" => BooleanZF.Join_d pairs B S

variable (up : UpField_d pairs B S z P)
local_alias "accepts" => fun x a => ∀ v, meetB x a v → M.mem v P

include alg up in
theoremₛ up_test (ap : M.mem a P) :
    ∃ H, UpField_d pairs B S z H ∧ ∀ x, M.mem x H ↔ M.mem x P ∧
      accepts x a ∧ ∀ y, negB x y → accepts y a := by
  obtainₛ H,cut := ⟪x ∈ P | (∀ u, BooleanZF.meet_sat_d(B,S,x,a,u) → u ∈ P) ∧
    ∀ y, BooleanZF.imp_sat_l(B,S,x,z,y) → ∀ v, BooleanZF.meet_sat_d(B,S,y,a,v) → v ∈ P⟫ using pairs
  have ha := up.1 _ ap
  obtain_dep ⟨n,an⟩ := alg.imp _ _ ha alg.bot_mem
  obtain_dep ⟨l,nl⟩ := alg.imp _ _ an.1 alg.bot_mem
  have eq₀ := alg.double_neg _ _ _ ha an nl
  subst l
  have second x (hx : M.mem x B) (joins : ∀ u, cupB x n u → M.mem u P) :
      ∀ y, negB x y → accepts y a := by
    intro y xy v m
    obtain_dep ⟨t,j⟩ := binary_join Z alg hx an.1
    obtain_dep ⟨d,td⟩ := alg.imp _ _ j.1 alg.bot_mem
    have eq := m.unique_l pairs alg.order
      ((complement_join Z alg.toBoolean_d hx an.1 j.1 xy nl td).mp j)
    exact eq.symm ▸ up.2.2.1 _ (joins _ j) _ td
  refine ⟨H,⟨fun _ h => up.1 _ ((cut _).mp h).1,?_,?_,?_⟩,cut⟩
  · intro t sup
    refine (cut t).mpr ⟨up.2.1 _ sup,?_,second t sup.1 ?_⟩
    · intro v m
      have eq := (meet_comm_d pairs m).unique_l pairs alg.order
        (meet_of_le_l pairs alg.order ha sup.1 (sup.2.1 _ ha))
      exact eq.symm ▸ ap
    intro v j
    exact up.2.1 v ⟨j.1,fun _ h => alg.order.trans _ _ _ h sup.1 j.1 (sup.2.1 _ h)
      (((j.2 _ j.1).mp (alg.order.refl _ j.1)).1),fun _ _ f => f _ j.1⟩
  · intro x xh y xy
    obtain ⟨xp,yes,no⟩ := (cut x).mp xh
    refine (cut y).mpr ⟨up.2.2.1 _ xp _ xy,no y xy,?_⟩
    intro t yt
    obtain rfl := alg.double_neg _ _ _ (up.1 _ xp) xy yt
    exact yes
  intro I ih dir x sup
  have ip : M.MemberSubset I P := fun _ h => ((cut _).mp (ih _ h)).1
  have sub : M.MemberSubset I B := fun _ h => up.1 _ (ip _ h)
  refine (cut x).mpr ⟨up.2.2.2 _ ip dir _ sup,?_,second x sup.1 ?_⟩
  · intro v m
    obtain_dep ⟨J,read,rise,s⟩ := cap_directed Z alg ha sub dir sup m
    apply up.2.2.2 _ _ rise _ s
    intro t ht
    obtain_dep ⟨y,hy,p⟩ := (read t).mp ht
    exact ((cut _).mp (ih _ hy)).2.1 _ p
  intro v j
  apply cup_directed Z alg up (up.2.2.1 _ ap _ an) sub dir sup j
  intro y hy d join
  obtain_dep ⟨b,yb⟩ := alg.imp _ _ (sub _ hy) alg.bot_mem
  obtain_dep ⟨c,dc⟩ := alg.imp _ _ join.1 alg.bot_mem
  obtain_dep ⟨e,ce⟩ := alg.imp _ _ dc.1 alg.bot_mem
  have m := (complement_join Z alg.toBoolean_d (sub _ hy) an.1 join.1 yb nl dc).mp join
  have cp := ((cut _).mp (ih _ hy)).2.2 _ yb _ m
  obtain rfl := alg.double_neg _ _ _ join.1 dc ce
  exact up.2.2.1 _ cp _ ce

include alg up in
theoremₛ monotone_algebra (sub : M.MemberSubset Q P) (closed : StableMeets_d pairs B S Q)
    (neg : NegClosed_d pairs B S z Q) :
    ∃ H, Old_d pairs B S z H ∧ M.MemberSubset Q H ∧ M.MemberSubset H P := by
  obtain_dep ⟨H,d,qh,hp,low⟩ := up_hull Z up sub
  have atQ : ∀ a, M.mem a Q → ∀ x, M.mem x H → ∀ v, meetB x a v → M.mem v H := by
    intro a aq x xh v m
    obtain_dep ⟨F,df,read⟩ := up_test Z alg d (qh _ aq)
    have qf : M.MemberSubset Q F := fun y yq => (read _).mpr
      ⟨qh _ yq,fun _ b => qh _ (closed _ yq _ aq _ b),
        fun _ t _ b => qh _ (closed _ (neg _ yq _ t) _ aq _ b)⟩
    exact ((read _).mp (low F df qf _ xh)).2.1 _ m
  have stable : StableMeets_d pairs B S H := by
    intro x xh y yh v m
    obtain_dep ⟨F,df,read⟩ := up_test Z alg d yh
    have qf : M.MemberSubset Q F := fun a aq => (read _).mpr
      ⟨qh _ aq,fun _ b => atQ _ aq _ yh _ (meet_comm_d pairs b),
        fun _ t _ b => atQ _ (neg _ aq _ t) _ yh _ (meet_comm_d pairs b)⟩
    exact ((read _).mp (low F df qf _ xh)).2.1 _ m
  have dyn : BooleanDynkin_d pairs B S z H :=
    ⟨d.1,d.2.1,fun _ xh _ yh _ _ _ n m => stable _ xh _ (d.2.2.1 _ yh _ n) _ m,d.2.2.2⟩
  exact ⟨H,dynkin_complete Z alg dyn stable,qh,hp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
