import StemJointName

/-! A simultaneous density and directedness invariant for all finite support prefixes. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Pieces_d / pieces_m (F K b S E B R) in M using J :=
  ⟪(∀ p ∈ B, ∃ r ∈ B, entry_sat_l(r,p,R) ∧ determined_sat_l(F,K,b,S,r)) ∧
    (∀ c, ∀ p ∈ B, marked_sat_l(F,K,b,S,E,c,p) →
      ∀ q ∈ B, marked_sat_l(F,K,b,S,E,c,q) →
        ∃ r ∈ B, marked_sat_l(F,K,b,S,E,c,r) ∧ entry_sat_l(r,p,R) ∧ entry_sat_l(r,q,R))⟫

set_predicate Prefix_d / prefix_m (F K b S E α) in M using J :=
  ⟪∀ B R, entry_sat_l(α,B,F) → entry_sat_l(α,R,K) → pieces_sat_l(F,K,b,S,E,B,R)⟫

end

theoremₛ last_mark (sys : Row_system_d pairs δ F K b)
    (hb : ent α B F) (hr : ent α R K)
    (ha : M.mem a B) (app : Row_append_d M α t a x p) (ne : x ≠ t)
    (mark : Marked_d pairs F K b S E c p) :
    ∃ s, M.mem s S ∧ Known_d M B R b a x s ∧ Answer_d M E c α s := by
  obtain_dep ⟨s,hs,as,ans⟩ := mark α x ((row_append_entry_l M app α x).mpr (Or.inr ⟨ne,rfl,rfl⟩))
  have cut := append_cut Z ((sys.stages α B R hb hr).rows a ha) app
  exact ⟨s,hs,assigned_top Z sys hb hr cut as,ans⟩

/-- Lift one row above a fixed stronger prefix. This is sufficient
when the other row omits its final coordinate. -/
theoremₛ lift_marked (sys : Row_system_d pairs δ F K b)
    (hb : ent α B F) (hr : ent α R K) (ord : M.IsOrdinal α)
    (link : Row_link_d pairs α B R D V) (nt : Name_d M B T)
    (two : Two_step_d M B R B b A T W C H) (repr : Row_repr_d M α t C H D V)
    (L : Cond_order_d M C H C)
    (hd : M.mem d C) (key : KPair_d M d a x) (app : Row_append_d M α t a x p)
    (mark : Marked_d pairs F K b S E c p)
    (ra : Below_d M B R B r a) (early : Marked_d pairs F K b S E c r) :
    ∃ u, M.mem u D ∧ Marked_d pairs F K b S E c u ∧ ent u p V ∧ ent u r V := by
  have row := sys.stages α B R hb hr
  obtain ⟨xw,ab,_⟩ := (two_step_mem_l two key).mp hd
  obtain_dep ⟨y,yx,yd⟩ := two_step_lift_l row.order zf two L nt hd key ra
  obtain_dep ⟨u,up⟩ := row_append_exists_l M kp α t r x
  have code : Row_code_d M α t y u := ⟨r,x,yx,up⟩
  have hu := (repr.conditions u).mpr ⟨y,yd.1,code⟩
  have rr := row.rows r ra.1
  refine ⟨u,hu,append_marked Z ord hb hr rr up early ?_,
    (repr.relation u p).mpr ⟨y,d,yd.1,hd,code,⟨a,x,key,app⟩,yd.2.2⟩,
    link.below u r hu (append_cut Z rr up)⟩
  intro ne
  obtain_dep ⟨s,hs,kx,ans⟩ := last_mark Z sys hb hr ab.1 app ne mark
  exact ⟨s,hs,known_mono Z row ⟨W,xw,two.closed⟩ ab.1 ra kx,ans⟩

include Z in
theoremₛ omitted (app : Row_append_d M α t a x p) (eq : x = t) : p = a :=
  row_append_unique_l M Z.1 app (Or.inl ⟨eq,rfl⟩)

end Centered
end InfinitaryCombinatorics.CountableSupport
