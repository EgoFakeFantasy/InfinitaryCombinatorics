import Formalizations.UniversalNull.DirectedTests

/-! Intersection with a fixed event transports the two Dynkin closure rules inside a complete Boolean algebra. -/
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

include hw alg ha in
theoremₛ cap_difference (hx : M.mem x B) (hy : M.mem y B)
    (yn : Imp_d pairs B S y z n) (m : meetB x n d) (r : meetB d a t)
    (p : meetB x a u) (q : meetB y a v) (vn : Imp_d pairs B S v z l) :
    meetB u l t := by
  refine ⟨r.1,?_⟩
  intro c hc
  have b := alg.toBoolean_d
  have forward (U : M.Domain) (st : State_d pairs B S z U) :
      M.mem t U ↔ M.mem u U ∧ M.mem l U := by
    rw [st.2.2.1 _ m.1 _ ha _ r,st.2.2.1 _ hx _ yn.1 _ m,st.2.2.2 _ hy _ yn,
      st.2.2.1 _ hx _ ha _ p,st.2.2.2 _ q.1 _ vn,st.2.2.1 _ hy _ ha _ q]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,fun e => h.1.2 e.1⟩,
      fun h => ⟨⟨h.1.1,fun e => h.2 ⟨e,h.1.2⟩⟩,h.1.2⟩⟩
  refine ⟨fun ct => ⟨states_test Z hw b hc p.1 ?_,states_test Z hw b hc vn.1 ?_⟩,
    fun h => states_test Z hw b hc r.1 ?_⟩
  · exact fun U st cu => ((forward U st).mp (st.2.1 _ cu _ r.1 ct)).1
  · exact fun U st cu => ((forward U st).mp (st.2.1 _ cu _ r.1 ct)).2
  exact fun U st cu => (forward U st).mpr ⟨st.2.1 _ cu _ p.1 h.1,st.2.1 _ cu _ vn.1 h.2⟩

include hw alg dy in
theoremₛ dynkin_test (ap : M.mem a P) :
    ∃ H, BooleanDynkin_d pairs B S z H ∧
      ∀ x, M.mem x H ↔ M.mem x P ∧ ∀ u, meetB x a u → M.mem u P := by
  obtainₛ H,read := ⟪x ∈ P | ∀ u, BooleanZF.meet_sat_d(B,S,x,a,u) → u ∈ P⟫ using pairs
  have ha := dy.1 _ ap
  refine ⟨H,⟨fun x h => dy.1 _ ((read x).mp h).1,?_,?_,?_⟩,read⟩
  · intro t sup
    refine (read t).mpr ⟨dy.2.1 t sup,?_⟩
    intro u tu
    have eq := (meet_comm_d pairs tu).unique_l pairs alg.order
      (meet_of_le_l pairs alg.order ha sup.1 (sup.2.1 _ ha))
    exact eq.symm ▸ ap
  · intro x xh y yh yx n d yn m
    obtain ⟨xp,xc⟩ := (read x).mp xh
    obtain ⟨yp,yc⟩ := (read y).mp yh
    have hx := dy.1 _ xp
    have hy := dy.1 _ yp
    refine (read _).mpr ⟨dy.2.2.1 _ xp _ yp yx _ _ yn m,?_⟩
    intro t r
    obtain_dep ⟨u,p⟩ := alg.meet _ _ hx ha
    obtain_dep ⟨v,q⟩ := alg.meet _ _ hy ha
    obtain_dep ⟨l,vn⟩ := alg.imp _ _ q.1 alg.bot_mem
    exact dy.2.2.1 _ (xc _ p) _ (yc _ q)
      (q.mono_l pairs alg.order hy ha hx ha p yx (alg.order.refl _ ha)) _ _ vn
      (cap_difference Z hw alg ha hx hy yn m r p q vn)
  intro I sub rise x sup
  have ip := fun y hy => ((read y).mp (sub y hy)).1
  refine (read _).mpr ⟨dy.2.2.2 I ip rise x sup,?_⟩
  intro u ax
  obtain_dep ⟨J,cut,dir,cap⟩ := cap_directed Z alg ha (fun y h => dy.1 _ (ip y h)) rise sup ax
  refine dy.2.2.2 J ?_ dir u cap
  intro v hv
  obtain_dep ⟨y,hy,q⟩ := (cut _).mp hv
  exact ((read _).mp (sub _ hy)).2 _ q

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
