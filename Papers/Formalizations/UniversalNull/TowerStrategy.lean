import Formalizations.UniversalNull.PlayChain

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
variable (sys : Fibres M B R B D S)
    (ord : Cond_order_d M T V T) (proj : fn F T D)
    (start : M.mem u T) (root : ent u d F)
variable (oa : M.IsOrdinal a)
    (inh : ∀ e, M.mem e D → ∃ p, M.mem p e)
    (lower : ∀ i f, M.IsOrdinal i → M.MemberSubset i a → fn f i T →
      (∀ j m, ent j m f → ent m u V) →
      (∀ j l m n, M.mem j l → ent j m f → ent l n f → ent n m V) →
      ∃ m, M.mem m T ∧ ent m u V ∧ ∀ j n, ent j n f → ent m n V)
    (mono : ∀ m n e g, ent m e F → ent n g F → ent m n V → ent e g S)
    (lift : ∀ m e g, ent m e F → M.mem g D → ent g e S →
      ∃ n, M.mem n T ∧ ent n g F ∧ ent n m V)

include sys ord proj root oa inh lower mono lift in
theoremₛ tower_strategy : ∃ H, Strategy_d pairs D S d a H := by
  obtain_dep ⟨H,legal,append⟩ := play_moves Z sys a T V F u
  refine ⟨H,?_⟩
  intro i s len hist
  have sub : M.MemberSubset i a := by
    rcases len with hi | hi
    · exact oa.transitive.memberSubset hi
    exact fun j hj => (hi j).mp hj
  obtain_dep ⟨f,ff,anchored,decr,old⟩ := history_chain Z legal hist
  obtain_dep ⟨m,hm,mu,all⟩ := lower i f hist.1.1 sub ff anchored decr
  obtain_dep ⟨e,he,me⟩ := proj.2.2 m hm
  have below : ExtendsHistory_d M V s m := by
    intro j t p n jt tn
    obtain_dep ⟨_,_,_,tl,jl,_⟩ := old j t jt
    obtain rfl := (kpair_injective_l M tn tl).2
    exact all _ _ jl
  have add := append _ _ sub hist
  refine ⟨e,he,mono _ _ _ _ me root mu,?_,?_⟩
  · intro _
    obtain_dep ⟨q,hq⟩ := inh _ he
    obtain_dep ⟨t,tm⟩ := (pairs).total q m
    exact ⟨t,add.1 t ⟨q,m,e,tm,hm,he,hq,me,mu,below⟩⟩
  intro j hj t jt
  obtain_dep ⟨p,l,g,tl,jl,hg,hp,lg⟩ := old j t jt
  refine ⟨⟨g,hg,mono _ _ _ _ me lg (all _ _ jl),p,hp,l,tl⟩,?_⟩
  intro v cut y hy ye q hq
  obtain_dep ⟨n,hn,ny,nm⟩ := lift _ _ _ me hy ye
  obtain_dep ⟨r,rn⟩ := (pairs).total q n
  have trans l (hl : M.mem l T) := ord.trans n m l hn hm hl nm
  refine ⟨r,add.2 _ hj _ cut _ ⟨q,n,y,rn,hn,hy,hq,ny,
    trans _ (proj.input_mem_of_pairMember root) mu,?_⟩,n,rn⟩
  intro k a x b ka ab
  have old' := ((cut.2 k a).mp ka).2
  obtain_dep ⟨_,_,_,al,kl,_⟩ := old _ _ old'
  obtain rfl := (kpair_injective_l M ab al).2
  exact trans _ (ff.output_mem_of_pairMember kl) (all _ _ kl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
