import YesMetaZFC.Model.Forcing.Boolean.RegularValues
import Formalizations.UniversalNull.ForestCompletion

/-! Regular-open complements detected by disjointness and transport of internal covers. -/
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
open Forest
open BooleanZF
variable (ord : Cond_order_d M N O N) (big : Cond_order_d M C S C)
    (old : Forest.Regular_d M N O I J z) (reg : Forest.Regular_d M C S D V z)
    (src : Cba_d pairs I J z) (dst : Cba_d pairs D V z)
    (ff : fn h I D)
    (mono : ∀ {a x b y}, ent a x h → ent b y h → ent a b J → ent x y V)
    (apart : ∀ {a x b y}, ent a x h → ent b y h → Meet_d pairs I J a b z → Meet_d pairs D V x y z)
    (push : ∀ {E d}, M.MemberSubset E I →
      (∀ s, M.mem s N → ∃ t, Below_d M N O N t s ∧ ∃ a, M.mem a E ∧ M.mem t a) →
      M.mem d C → ∃ y, Below_d M C S C y d ∧ ∃ a x, M.mem a E ∧ ent a x h ∧ M.mem y x)

include Z big reg push in
theoremₛ by_cover (hd : M.mem d C) (hy : M.mem Y D) (sub : M.MemberSubset E I)
    (cover : ∀ s, M.mem s N → ∃ t, Below_d M N O N t s ∧ ∃ a, M.mem a E ∧ M.mem t a)
    (use : ∀ a x, M.mem a E → ent a x h → ∀ t, Below_d M C S C t d → M.mem t x → M.mem t Y) :
    M.mem d Y := by
  apply ((reg.1 _).mp hy).2.2 d hd (fun eq => KP.mem_irrefl_d kp C (eq ▸ hd))
  intro q qd
  obtain ⟨t,tq,a,x,ae,ax,tx⟩ := push sub cover qd.1
  exact ⟨t,tq,use a x ae ax t (below_trans_l big hd tq qd) tx⟩

include ord old src in
theoremₛ decide_open (ha : M.mem a I) (neg : Imp_d pairs I J a z n)
    (hs : M.mem s N) : ∃ t, Below_d M N O N t s ∧ (M.mem t a ∨ M.mem t n) := by
  by_cases yes : ∃ t, Below_d M N O N t s ∧ M.mem t a
  · obtain ⟨t,ts,ta⟩ := yes
    exact ⟨t,ts,.inl ta⟩
  have ne : s ≠ N := fun eq => KP.mem_irrefl_d kp N (eq ▸ hs)
  exact ⟨s,below_refl_l ord hs ne,.inr
    ((ropen_neg_values_l zf ord old.1 old.2.2 src.toBoolean_d old.2.1 ha neg _).mpr
      ⟨hs,ne,fun t ts ta => yes ⟨t,ts,ta⟩⟩)⟩

include reg src dst ff apart in
theoremₛ exclude_neg (ax : ent a x h) (ny : ent n y h) (neg : Imp_d pairs I J a z n)
    (dx : M.mem d x) (td : Below_d M C S C t d) : ¬ M.mem t y := by
  have ha := ff.input_mem_of_pairMember ax
  have op := (reg.1 _).mp (ff.output_mem_of_pairMember ax)
  have tx := op.2.1 d t (op.1 _ dx).1 td dx
  obtain ⟨m,cut⟩ := src.meet _ _ ha neg.1
  have eq := (src.toBoolean_d.neg_test_l pairs ha ha neg cut).mp (src.order.refl _ ha)
  subst m
  intro ty
  exact reg.2.1 t ((ropen_meet_values_l zf reg.1 reg.2.2 dst.toBoolean_d
    (ff.output_mem_of_pairMember ax) (ff.output_mem_of_pairMember ny) (apart ax ny cut) t).mpr ⟨tx,ty⟩)

include ord big old reg src dst ff apart push in
theoremₛ cover_neg (ax : ent a x h) (ny : ent n y h) (neg : Imp_d pairs I J a z n) :
    Imp_d pairs D V x z y := by
  have ha := ff.input_mem_of_pairMember ax
  have hx := ff.output_mem_of_pairMember ax
  have hy := ff.output_mem_of_pairMember ny
  obtain ⟨u,nu⟩ := dst.imp x z hx dst.bot_mem
  have cut := ropen_neg_values_l zf big reg.1 reg.2.2 dst.toBoolean_d reg.2.1 hx nu
  obtainₛ E,pick := ⟪i ∈ I | i = a ∨ i = n⟫
  have eq : u = y := by
    apply Z.1.eq_of_same_members
    intro d
    refine (cut d).trans ⟨?_,?_⟩
    · rintro ⟨dc,_,no⟩
      apply by_cover Z big reg push dc hy (E := E) (fun i hi => ((pick _).mp hi).1)
      · intro s hs
        obtain ⟨t,ts,ta|tn⟩ := decide_open Z ord old src ha neg hs
        · exact ⟨t,ts,a,(pick _).mpr ⟨ha,.inl rfl⟩,ta⟩
        exact ⟨t,ts,n,(pick _).mpr ⟨neg.1,.inr rfl⟩,tn⟩
      intro i v ie iv t td tv
      rcases ((pick _).mp ie).2 with rfl|rfl
      · exact (no t td ((ff.1.2 _ _ _ iv ax) ▸ tv)).elim
      exact (ff.1.2 _ _ _ iv ny) ▸ tv
    intro dy
    have op := (reg.1 _).mp hy
    obtain ⟨dc,dn⟩ := op.1 _ dy
    exact ⟨dc,dn,fun t td tx => exclude_neg Z reg src dst ff apart ax ny neg tx
      (below_refl_l big td.1 td.2.1) (op.2.1 _ _ dc td dy)⟩
  exact eq ▸ nu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
