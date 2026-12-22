import Formalizations.UniversalNull.PredenseOrder

/-! A monotone map preserving disjointness and all internal predense families is a complete Boolean homomorphism. -/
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

include ord big old reg src dst ff mono apart push in
theoremₛ predense_hom : Cbh_d pairs I J z D V z h := by
  have negs {a n x y} (ax : ent a x h) (ny : ent n y h) (neg : Imp_d pairs I J a z n) :=
    cover_neg Z ord big old reg src dst ff apart push ax ny neg
  refine ⟨⟨ff,?_,?_,fun _ _ _ _ ax ny neg => negs ax ny neg⟩,?_⟩
  · obtain ⟨x,hx,zx⟩ := ff.2.2 z src.bot_mem
    have e := (meet_of_le_l pairs dst.order hx hx (dst.order.refl _ hx)).unique_l pairs dst.order
      (apart zx zx (meet_of_le_l pairs src.order src.bot_mem src.bot_mem (src.order.refl _ src.bot_mem)))
    exact e ▸ zx
  · intro a b m x y v ax by' mv cut
    have ha := ff.input_mem_of_pairMember ax
    have hb := ff.input_mem_of_pairMember by'
    have hx := ff.output_mem_of_pairMember ax
    have hy := ff.output_mem_of_pairMember by'
    have hv := ff.output_mem_of_pairMember mv
    have lim := meet_bounds_d pairs src.order cut
    refine ⟨hv,fun r hr => ⟨fun rv =>
      ⟨dst.order.trans r v x hr hv hx rv (mono mv ax lim.1),
       dst.order.trans r v y hr hv hy rv (mono mv by' lim.2)⟩,?_⟩⟩
    rintro ⟨rx,ry⟩
    obtain ⟨n,na⟩ := src.imp a z ha src.bot_mem
    obtain ⟨l,lb⟩ := src.imp b z hb src.bot_mem
    obtainₛ E,pick := ⟪i ∈ I | i = m ∨ i = n ∨ i = l⟫
    refine (reg.2.2 _ _).mpr ⟨hr,hv,?_⟩
    intro d dr
    have dc := (((reg.1 _).mp hr).1 _ dr).1
    apply by_cover Z big reg push dc hv (E := E) (fun i hi => ((pick _).mp hi).1)
    · intro s hs
      obtain ⟨t,ts,ta|tn⟩ := decide_open Z ord old src ha na hs
      · obtain ⟨q,qt,qb|ql⟩ := decide_open Z ord old src hb lb ts.1
        · exact ⟨q,below_trans_l ord hs qt ts,m,(pick _).mpr ⟨cut.1,.inl rfl⟩,
            (ropen_meet_values_l zf old.1 old.2.2 src.toBoolean_d ha hb cut q).mpr
              ⟨((old.1 _).mp ha).2.1 _ _ ts.1 qt ta,qb⟩⟩
        exact ⟨q,below_trans_l ord hs qt ts,l,(pick _).mpr ⟨lb.1,.inr (.inr rfl)⟩,ql⟩
      exact ⟨t,ts,n,(pick _).mpr ⟨na.1,.inr (.inl rfl)⟩,tn⟩
    intro i u ie iu t td tu
    rcases ((pick _).mp ie).2 with rfl|rfl|rfl
    · exact (ff.1.2 _ _ _ iu mv) ▸ tu
    · exact (exclude_neg Z reg src dst ff apart ax iu na (((reg.2.2 _ _).mp rx).2.2 d dr) td tu).elim
    exact (exclude_neg Z reg src dst ff apart by' iu lb (((reg.2.2 _ _).mp ry).2.2 d dr) td tu).elim
  intro A a x sub sup ax
  refine ⟨fun b y ba by' => mono by' ax (sup.2.1 _ ba),?_⟩
  intro Y hy upper
  have hx := ff.output_mem_of_pairMember ax
  obtain ⟨n,na⟩ := src.imp a z sup.1 src.bot_mem
  obtain ⟨U,un,join⟩ := ropen_sup_values_l zf ord old.1 old.2.2 src.order sub sup
  obtainₛ E,pick := ⟪i ∈ I | i ∈ A ∨ i = n⟫
  refine (reg.2.2 _ _).mpr ⟨hx,hy,?_⟩
  intro d dx
  have dc := (((reg.1 _).mp hx).1 _ dx).1
  apply by_cover Z big reg push dc hy (E := E) (fun i hi => ((pick _).mp hi).1)
  · intro s hs
    obtain ⟨t,ts,ta|tn⟩ := decide_open Z ord old src sup.1 na hs
    · obtain ⟨q,qt,qu⟩ := ((join _).mp ta).2.2 _ (below_refl_l ord ts.1 ts.2.1)
      obtain ⟨b,ba,qb⟩ := (un _).mp qu
      exact ⟨q,below_trans_l ord hs qt ts,b,(pick _).mpr ⟨sub _ ba,.inl ba⟩,qb⟩
    exact ⟨t,ts,n,(pick _).mpr ⟨na.1,.inr rfl⟩,tn⟩
  intro i v ie iv t td tv
  rcases ((pick _).mp ie).2 with ia|rfl
  · exact ((reg.2.2 _ _).mp (upper _ _ ia iv)).2.2 _ tv
  exact (exclude_neg Z reg src dst ff apart ax iv na dx td tv).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
