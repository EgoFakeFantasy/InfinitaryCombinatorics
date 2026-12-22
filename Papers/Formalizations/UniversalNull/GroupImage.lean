import Formalizations.UniversalNull.ActionGeneration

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
open Forest Insertion
open Support
variable {g₀ g₁ g₂ g₃ h₀ h₁ h₂ h₃ : M.Domain}
variable (grp : AutGroup_d M K L G)
variable {moved : M.Domain → M.Domain → Prop}
variable (action : ∀ {g h}, M.mem g G → moved g h → Aut_d M D V D h)
    (lift : ∀ g, M.mem g G → ∃ h, moved g h)
    (comp : ∀ {g₁ g₂ g₃ h₁ h₂ h₃}, M.mem g₁ G → M.mem g₂ G → M.mem g₃ G →
      moved g₁ h₁ → moved g₂ h₂ → moved g₃ h₃ → Composite_d M g₁ g₂ g₃ →
      ∀ {x y u}, ent x y h₁ → ent y u h₂ → ent x u h₃)

include grp in
theoremₛ compose_unit (hi : M.mem i G) (id : ∀ x, M.mem x K → ent x x i)
    (hg : M.mem g G) : Composite_d M g i g := by
  intro x y
  constructor
  · exact fun xy => ⟨y,xy,id y ((grp.1 g hg).domain _ _ xy).2⟩
  rintro ⟨v,xv,vy⟩
  exact (grp.1 i hi).functional _ _ _ (id v ((grp.1 g hg).domain _ _ xv).2) vy ▸ xv

include grp action comp
theoremₛ image_unit (hi : M.mem i G) (id : ∀ x, M.mem x K → ent x x i)
    (mi : moved i h) (hx : M.mem x D) : ent x x h := by
  obtain_dep ⟨y,yx⟩ := (action hi mi).onto x hx
  obtain_dep ⟨u,xu⟩ := (action hi mi).total x hx
  exact (action hi mi).functional _ _ _ (comp hi hi hi mi mi mi
    (compose_unit grp hi id hi) yx xu) yx ▸ xu

include Z lift in
theoremₛ image_unique (hg : M.mem g G) (one : moved g h₁) (two : moved g h₂) : h₁ = h₂ := by
  obtain_dep ⟨i,hi,id⟩ := grp.2.1
  obtain_dep ⟨j,mj⟩ := lift i hi
  have send {h k} (mh : moved g h) (mk : moved g k) {x y} (xy : ent x y h) : ent x y k :=
    comp hg hi hg mh mj mk (compose_unit grp hi id hg) xy
      (image_unit grp action comp hi id mj ((action hg mh).domain _ _ xy).2)
  exact aut_same Z (action hg one) (action hg two) (fun _ _ => ⟨send one two,send two one⟩)

theoremₛ push_group (ff : fn f G H) (ran : ∀ h, M.mem h H ↔ ∃ g, ent g h f)
    (maps : ∀ g h, ent g h f → moved g h) : AutGroup_d M D V H := by
  have inv h (hh : M.mem h H) : ∃ g, M.mem g G ∧ moved g h := by
    obtain_dep ⟨g,gh⟩ := (ran h).mp hh
    exact ⟨g,ff.input_mem_of_pairMember gh,maps g h gh⟩
  have get g (hg : M.mem g G) : ∃ h, M.mem h H ∧ moved g h := by
    obtain_dep ⟨h,hh,gh⟩ := ff.2.2 _ hg
    exact ⟨h,hh,maps g h gh⟩
  have act h (hh : M.mem h H) : Aut_d M D V D h := by
    obtain_dep ⟨g,hg,gh⟩ := inv h hh
    exact action hg gh
  obtain_dep ⟨i,hi,id⟩ := grp.2.1
  obtain_dep ⟨j,hj,mj⟩ := get i hi
  have fix x (hx : M.mem x D) := image_unit grp action comp hi id mj hx
  refine ⟨act,⟨j,hj,fix⟩,?_,?_⟩
  · intro h hh
    obtain_dep ⟨g,hg,gh⟩ := inv h hh
    obtain_dep ⟨a,ha,op⟩ := grp.2.2.1 _ hg
    obtain_dep ⟨b,hb,ab⟩ := get a ha
    have gi : Composite_d M g a i := by
      intro x y
      constructor
      · intro xy
        have hx := ((grp.1 i hi).domain x y xy).1
        obtain_dep ⟨u,xu⟩ := (grp.1 g hg).total _ hx
        have eq := (grp.1 i hi).functional x x y (id _ hx) xy
        subst y
        exact ⟨u,xu,(op _ _).mpr xu⟩
      rintro ⟨v,xv,vy⟩
      have eq := (grp.1 g hg).injective x y v xv ((op _ _).mp vy)
      subst y
      exact id x ((grp.1 g hg).domain _ _ xv).1
    refine ⟨b,hb,?_⟩
    intro x y
    constructor
    · intro xy
      obtain_dep ⟨u,ux⟩ := (act h hh).onto _ ((act b hb).domain _ _ xy).1
      exact (act j hj).functional u u y (fix u ((act h hh).domain _ _ ux).1)
        (comp hg ha hi gh ab mj gi ux xy) ▸ ux
    intro yx
    obtain_dep ⟨u,xu⟩ := (act b hb).total _ ((act h hh).domain _ _ yx).2
    exact (act j hj).functional y u y (comp hg ha hi gh ab mj gi yx xu)
      (fix _ ((act h hh).domain _ _ yx).1) ▸ xu
  intro a ha b hb
  obtain_dep ⟨r,hr,ra⟩ := inv a ha
  obtain_dep ⟨s,hs,sb⟩ := inv b hb
  obtain_dep ⟨t,ht,rs⟩ := grp.2.2.2 _ hr _ hs
  obtain_dep ⟨c,hc,tc⟩ := get t ht
  refine ⟨c,hc,?_⟩
  intro x y
  have go {x u v} (xu : ent x u a) (uv : ent u v b) := comp hr hs ht ra sb tc rs xu uv
  constructor
  · intro xy
    obtain_dep ⟨u,xu⟩ := (act a ha).total _ ((act c hc).domain _ _ xy).1
    obtain_dep ⟨v,uv⟩ := (act b hb).total _ ((act a ha).domain _ _ xu).2
    exact ⟨u,xu,(act c hc).functional x v y (go xu uv) xy ▸ uv⟩
  exact fun ⟨u,xu,uy⟩ => go xu uy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
