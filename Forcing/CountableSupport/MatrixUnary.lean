import MatrixBits

/-! Realizing every digit on an unused row and uniqueness at compatible conditions. -/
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
theoremₛ write_word (hw : M.IsOmega w) (square : prod X w w)
    (ho : M.mem o Y) (hl : M.mem l Y) (hp : Fn_d pairs w X Y p)
    (hn : M.mem n w) (fresh' : ∀ a v, ent a v p → ∀ j, ¬KPair_d M a n j) (hm : M.mem m w) :
    ∃ r, Fn_d pairs w X Y r ∧ M.MemberSubset p r ∧ Unary_d M o l r n m := by
  obtain_dep ⟨q,hq,edge⟩ := zeros Z hw square ho hn hm
  obtain_dep ⟨a,key⟩ := pairs.total n m
  obtain_dep ⟨d,v,tag,un,pfn,bit⟩ := ZF.pfn_insert_l pairs zf hq.1
    ((square a).mpr ⟨n,hn,m,hm,key⟩) hl (by
      rintro ⟨u,au⟩
      obtain_dep ⟨_,j,hj,aj⟩ := (edge _ _).mp au
      have eq := (kpair_injective_l M key aj).2
      exact KP.mem_irrefl_d kp m (eq.symm ▸ hj))
  have dd : Fn_d pairs w X Y d := ⟨pfn,ZF.finite_insert_l pairs zf hw hq.2 un⟩
  obtain_dep ⟨r,hr,pr,dr⟩ := ZF.fn_union_l pairs zf hw hp dd (by
    rintro x y z xy ⟨u,k,hu⟩
    rcases (un u).mp hu with uq | eq
    · obtain_dep ⟨_,j,_,pair⟩ := (edge _ _).mp ⟨u,k,uq⟩
      exact (fresh' x y xy j pair).elim
    subst u
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k tag
    exact (fresh' _ _ xy _ key).elim)
  obtain_dep ⟨u,tag',ud⟩ := bit
  refine ⟨r,hr,pr,⟨a,key,u,tag',dr u ud⟩,?_⟩
  intro j hj
  obtain_dep ⟨x,pair⟩ := pairs.total n j
  obtain_dep ⟨z,k,zq⟩ := (edge x o).mpr ⟨rfl,j,hj,pair⟩
  exact ⟨x,pair,z,k,dr z ((un z).mpr (.inl zq))⟩

theoremₛ bit_mono (sub : M.MemberSubset p q) (bit : BitAt_d M p n k c) :
    BitAt_d M q n k c := by
  obtain_dep ⟨a,key,v,tag,hv⟩ := bit
  exact ⟨a,key,v,tag,sub v hv⟩

theoremₛ bit_unique (hp : Fn_d pairs w X Y p) (a : BitAt_d M p n k u)
    (b : BitAt_d M p n k v) : u = v := by
  obtain_dep ⟨x,key,h⟩ := a
  obtain_dep ⟨y,tag,g⟩ := b
  obtain rfl := kpair_unique_l M Z.1 key tag
  exact hp.1.1.2 _ _ _ h g

theoremₛ unary_unique (hw : M.IsOmega w) (ne : o ≠ l) (hm : M.mem m w) (hk : M.mem k w)
    (a : Unary_d M o l p n m) (b : Unary_d M o l q n k)
    (hr : Fn_d pairs w X Y r) (pr : M.MemberSubset p r) (qr : M.MemberSubset q r) : m = k := by
  rcases Structure.IsOrdinal.trichotomy Z.1 (hw.members_areOrdinals kp m hm)
      (hw.members_areOrdinals kp k hk) (KP.difference_exists_d kp)
      (KP.intersection_exists_d kp m k) with eq | lt | gt
  · exact Z.1.eq_of_same_members _ _ eq
  · exact (ne (bit_unique Z hr (bit_mono qr (b.2 m lt)) (bit_mono pr a.1))).elim
  exact (ne (bit_unique Z hr (bit_mono pr (a.2 k gt)) (bit_mono qr b.1))).elim

end Matrix
end InfinitaryCombinatorics.CountableSupport
