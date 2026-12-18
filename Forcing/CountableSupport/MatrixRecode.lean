import MatrixSuccessor

/-! From raw pairs to YesMetaZFC's partial-function conditions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

/-- Compatibility only needs surjectivity. A condition may have several equivalent codes. -/
theoremₛ surjective_cmp (fn : func F B D)
    (onto : M.IsSetSurjectiveOnto pairs F B D)
    (edge : ∀ a b x y, ent a x F → ent b y F → (ent x y V ↔ ent a b R))
    (ax : ent a x F) (by' : ent b y F) : cmp D V D x y ↔ cmp B R B a b := by
  constructor
  · rintro ⟨z,zx,zy⟩
    obtain_dep ⟨r,hr,rz⟩ := onto z zx.1
    exact ⟨r,⟨hr,nz Z hr,(edge _ _ _ _ rz ax).mp zx.2.2⟩,(edge _ _ _ _ rz by').mp zy⟩
  rintro ⟨r,ra,rb⟩
  obtain_dep ⟨z,hz,rz⟩ := fn.2.2 r ra.1
  exact ⟨z,⟨hz,nz Z hz,(edge _ _ _ _ rz ax).mpr ra.2.2⟩,(edge _ _ _ _ rz by').mpr rb⟩

/-- Compatibility is unchanged by recoding the conditions. -/
theoremₛ recode_cmp (bij : M.IsSetBijectionFromTo pairs F B D)
    (edge : ∀ a b x y, ent a x F → ent b y F → (ent x y V ↔ ent a b R))
    (ax : ent a x F) (by' : ent b y F) : cmp D V D x y ↔ cmp B R B a b :=
  surjective_cmp Z bij.1.1 bij.2 edge ax by'

/-- Transport a complete inclusion through a commuting pair of
order isomorphisms, taking the image of a reduction as reduction. -/
theoremₛ recode {C' J' E' I' : M.Domain} (sub : Complete_d M C J C' J')
    (left : M.IsSetBijectionFromTo pairs F C E)
    (right : M.IsSetBijectionFromTo pairs G C' E')
    (le : ∀ a b x y, ent a x F → ent b y F → (ent x y I ↔ ent a b J))
    (ri : ∀ a b x y, ent a x G → ent b y G → (ent x y I' ↔ ent a b J'))
    (agree : ∀ a x, ent a x F → ent a x G) : Complete_d M E I E' I' := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    obtain_dep ⟨a,_,ax⟩ := left.2 x hx
    exact right.1.1.output_mem_of_pairMember (agree a x ax)
  · intro x hx y hy
    obtain_dep ⟨a,ha,ax⟩ := left.2 x hx
    obtain_dep ⟨b,hb,by'⟩ := left.2 y hy
    exact (ri a b x y (agree _ _ ax) (agree _ _ by')).trans
      ((sub.2.1 a ha b hb).trans (le _ _ _ _ ax by').symm)
  · intro x hx y hy
    obtain_dep ⟨a,ha,ax⟩ := left.2 x hx
    obtain_dep ⟨b,hb,by'⟩ := left.2 y hy
    exact (recode_cmp Z right ri (agree _ _ ax) (agree _ _ by')).trans
      ((sub.2.2.1 a ha b hb).trans (recode_cmp Z left le ax by').symm)
  intro x hx
  obtain_dep ⟨a,ha,ax⟩ := right.2 x hx
  obtain_dep ⟨b,hb,red⟩ := sub.2.2.2 a ha
  obtain_dep ⟨y,hy,by'⟩ := left.1.1.2.2 b hb
  refine ⟨y,hy,?_⟩
  intro z hz zy
  obtain_dep ⟨c,hc,cz⟩ := left.2 z hz
  exact (recode_cmp Z right ri ax (agree _ _ cz)).mpr (red _ hc ((le _ _ _ _ cz by').mp zy))

variable {W' C' J' : M.Domain}
variable (sq : Square M B R D V b A T P S W W' C J C' J')
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
include Z sq
variable (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
variable (big : Forces_d M D V D (preord_m .newest (.bound 1)) (ord_env_l M P S) b)
include pre big onto

/-- The same top name on both rows makes the omission of a top
coordinate commute with the inclusion. -/
theoremₛ Square.next {E' I' : M.Domain} (lo : Row_stage_d M α B R b) (hi : Row_stage_d M α D V b)
    (left : Row_repr_d M α t C J E I) (right : Row_repr_d M α t C' J' E' I') :
    Complete_d M E I E' I' := by
  obtain_dep ⟨F,hf,ef,lf⟩ := row_repr_map_l zf sq.left lo.rows left
  obtain_dep ⟨G,hg,eg,lg⟩ := row_repr_map_l zf sq.right hi.rows right
  have sub := sq.complete Z enum onto pre big
  refine recode Z sub hf hg lf lg ?_
  intro a x ax
  obtain ⟨ha,key⟩ := (ef a x).mp ax
  exact (eg a x).mpr ⟨sub.1 a ha,key⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
