import MorassTwoCoincidence
import MorassStraightInclusions

/-! # Inclusions are forced by directed lower limits

At a limit, an arrow hitting a point inside its source ordinal
covers every smaller point. Factor two hits through a common last
arrow and precompose that arrow with the earlier inclusion. The
proof works in the model and requires no straightening hypothesis.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


theoremₛ not_below_input (Z : M.Models ZF) (af : Arrow_d u v f)
    (ou : M.IsOrdinal u) (xy : Rd_entry_d x y f) : ¬ M.mem y x := by
  intro l
  obtainₛ P, read := ⟪r ∈ u | ∃ s ∈ r, rd_entry0_sat_l(r,s,f)⟫
  obtain ⟨r,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨x,(read x).mpr ⟨(af.fn.bound_l xy).1,y,l,xy⟩⟩
  obtain ⟨ru,s,sr,rs⟩ := (read _).mp m
  have su := ou.transitive _ ru _ sr
  obtain ⟨z,sz⟩ := af.get su
  exact min s ((read s).mpr ⟨su,z,(af.strict sz rs).mp sr,sz⟩) sr

theoremₛ not_below_source (Z : M.Models ZF) (af : Arrow_d u w f)
    (ou : M.IsOrdinal u) (ow : M.IsOrdinal w) (xy : Rd_entry_d x y f) :
    Le_d x y := by
  obtain ⟨xu,yw⟩ := af.fn.bound_l xy
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ou.mem xu) (ow.mem yw) with e|l|l
  · exact .inl e
  · exact .inr l
  exact (not_below_input Z af ou xy l).elim

theoremₛ fixed_on_range (Z : M.Models ZF) (af : Arrow_d u w f)
    (ou : M.IsOrdinal u) (oy : M.IsOrdinal y)
    (hit : ∀ z, M.mem z y → ∃ r, Rd_entry_d r z f)
    (xy : Rd_entry_d x y f) : x = y ∧ Fixed_d x f := by
  obtainₛ P, read := ⟪r ∈ u | ∃ s,
    (rd_entry0_sat_l(r,s,f) ∧ Le_d(s,y)) ∧ ¬ Same_d(r,s)⟫
  have eq : ∀ {r s}, Rd_entry_d r s f → Le_d s y → r = s := by
    intro r s m h
    refine same_position Z ou (fun a b => Rd_entry_d a b f ∧ Le_d b y) read
      ?_ ?_ (af.fn.bound_l m).1 ⟨m,h⟩
    · rintro a b d ⟨e,k⟩ da
      obtain ⟨z,dz⟩ := af.get (ou.transitive _ (af.fn.bound_l e).1 _ da)
      have zb := (af.strict dz e).mp da
      exact ⟨z,zb,dz,.inr (k.below oy zb)⟩
    rintro a b z ⟨e,k⟩ zb
    have zy := k.below oy zb
    obtain ⟨d,dz⟩ := hit _ zy
    exact ⟨d,(af.strict dz e).mpr zb,dz,.inr zy⟩
  refine ⟨eq xy (.inl rfl),?_⟩
  intro a ax
  obtain ⟨b,e⟩ := af.get (ou.transitive _ (af.fn.bound_l xy).1 _ ax)
  exact (eq e (.inr ((af.strict e xy).mp ax))).symm ▸ e

namespace Initial
variable (st : Stage Z D H)
include st

theoremₛ some_map (kh : M.mem k H) (jk : M.mem j k) : ∃ f, Map_d D j k f := by
  obtain ⟨_,_,ck⟩ := st.cell kh
  obtain ⟨x,h⟩ := (st.row kh ck).2.1
  obtain ⟨_,f,l,_⟩ := st.reaches kh _ jk x ⟨_,_,ck,h⟩
  exact ⟨f,l⟩

theoremₛ subset (kh : M.mem k H) (jk : M.mem j k)
    (cj : Cell_d D j u A) (ck : Cell_d D k w B) : M.MemberSubset u w := by
  obtain ⟨f,p⟩ := some_map st kh jk
  have af := st.arrow kh cj ck p
  have ow := (st.row kh ck).1
  intro x xu
  obtain ⟨_,xy⟩ := af.get xu
  exact (not_below_source Z af (st.row (st.down kh jk) cj).1 ow xy).inside ow (af.fn.bound_l xy).2

theoremₛ widened (kh : M.mem k H) (s : M.SuccessorOf k j)
    (cj : Cell_d D j u A) (ck : Cell_d D k w B) : M.mem u w := by
  obtain ⟨_,_,_,_,e,⟨_,_,_,y,l,o⟩,_⟩ := (st.row kh ck).fork s cj
  have ow := (st.row kh ck).1
  have yw := ((st.row kh ck).map s.predecessor_mem cj e).fn.bound_l l |>.2
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (st.row (st.down kh s.predecessor_mem) cj).1
      (ow.mem yw) with rfl|m|m
  · exact yw
  · exact ow.transitive _ yw _ m
  exact (o m).elim

theoremₛ grow (kh : M.mem k H) (ik : M.mem i k)
    (ci : Cell_d D i u A) (ck : Cell_d D k w B) : M.mem u w := by
  obtain ⟨j,oj,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (st.ord.mem (st.down kh ik))
  rcases Le_d.succ_le Z s oj (st.ord.mem kh) ik with rfl|jk
  · exact widened st kh s ci ck
  obtain ⟨_,_,cj⟩ := st.cell (st.down kh jk)
  exact subset st kh jk cj ck _ (widened st (st.down kh jk) s ci cj)

theoremₛ covered (kh : M.mem k H) (lim : M.IsLimitOrdinal k)
    (cj : Cell_d D j u A) (ck : Cell_d D k w B)
    (prev : ∀ l, M.mem l k → ∀ v C, Cell_d D l v C → Includes_d D l C)
    (p : Map_d D j k f) (xy : Rd_entry_d x y f) (yu : M.mem y u)
    (z : M.Domain) (zy : M.mem z y) : ∃ r, Rd_entry_d r z f := by
  have af := st.arrow kh cj ck p
  have ow := (st.row kh ck).1
  have zw := ow.transitive _ (af.fn.bound_l xy).2 _ zy
  obtain ⟨b,g,n,e⟩ := st.reaches kh _ p.1 z ⟨_,_,ck,zw⟩
  obtain ⟨l,lk,jl,v,C,h,r,s,cl,lh,jr,js,pr,ps⟩ :=
    (st.row kh ck).directed lim p.1 (st.entry kh ck p) (st.entry kh ck n)
  have hl : Map_d D l k h := ⟨lk,_,_,ck,lh⟩
  have lh' := st.down kh lk
  have ah := st.arrow kh cl ck hl
  obtain ⟨c,_,cy⟩ := st.mid kh (show Map_d D j l r from ⟨jl,_,_,cl,jr⟩) hl p pr xy
  obtain ⟨d,_,dz⟩ := st.mid kh (show Map_d D j l s from ⟨jl,_,_,cl,js⟩) hl n ps e
  have ou := (st.row (st.down kh p.1) cj).1
  have cu := (not_below_source Z ah (st.row lh' cl).1 ow cy).inside ou yu
  have dc := (ah.strict dz cy).mpr zy
  obtain ⟨t',m,fix⟩ := prev _ lk _ _ cl _ jl _ _ cj
  obtain ⟨g',l',r'⟩ := st.compose kh (show Map_d D j l t' from ⟨jl,_,_,cl,m⟩) hl
  have y' := r' _ _ _ (fix _ cu) cy
  have z' := r' _ _ _ (fix _ (ou.transitive _ cu _ dc)) dz
  exact ⟨d,(st.agree kh l' p y' xy).2 _ dc _ z'⟩

theoremₛ limit (kh : M.mem k H) (lim : M.IsLimitOrdinal k) (ck : Cell_d D k w B)
    (prev : ∀ l, M.mem l k → ∀ v C, Cell_d D l v C → Includes_d D l C) :
    Includes_d D k B := by
  intro i ik u A ci
  obtain ⟨j,jk,ij⟩ := lim.2.2 _ ik
  have jh := st.down kh jk
  obtain ⟨v,C,cj⟩ := st.cell jh
  have uv := grow st jh ij ci cj
  have uw := grow st kh ik ci ck
  obtain ⟨x,f,p,e⟩ := st.reaches kh _ jk u ⟨w,B,ck,uw⟩
  obtain ⟨eq,fix⟩ := fixed_on_range Z (st.arrow kh cj ck p) (st.row jh cj).1
    ((st.row kh ck).1.mem uw) (covered st kh lim cj ck prev p e uv) e
  obtain ⟨g,n,h⟩ := prev _ jk _ _ cj _ ij _ _ ci
  obtain ⟨t',l,r⟩ := st.compose kh (show Map_d D i j g from ⟨ij,_,_,cj,n⟩) p
  exact ⟨t',st.entry kh ck l,fun _ m => r _ _ _ (h _ m) (fix _ (eq.symm ▸ m))⟩

theoremₛ successor (kh : M.mem k H) (s : M.SuccessorOf k j) (ck : Cell_d D k w B)
    (prev : ∀ l, M.mem l k → ∀ v C, Cell_d D l v C → Includes_d D l C) :
    Includes_d D k B := by
  have jk := s.predecessor_mem
  have jh := st.down kh jk
  obtain ⟨v,C,cj⟩ := st.cell jh
  obtain ⟨f,_,p,fix,_⟩ := (st.row kh ck).fork s cj
  intro i ik u A ci
  rcases pred_cases Z s ik with rfl|ij
  · obtain ⟨rfl,_⟩ := st.diag.1.eq jh cj ci
    exact ⟨f,p,fix⟩
  obtain ⟨g,n,h⟩ := prev _ jk _ _ cj _ ij _ _ ci
  obtain ⟨t',m,l⟩ := ((st.row kh ck).triangle ij jk cj).1 _ _ n p
  exact ⟨t',m,fun _ a => l _ _ _ (h _ a) (fix _ (subset st jh ij ci cj _ a))⟩

theoremₛ inclusions : Inclusions_d D H := by
  obtainₛ X, read := ⟪k ∈ H | ∃ w B, Cell_d(D,k,w,B) ∧ ¬ Includes_d(D,k,B)⟫
  intro j jh v C cj
  apply Classical.byContradiction
  intro n
  obtain ⟨k,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨j,(read j).mpr ⟨jh,v,C,cj,n⟩⟩
  obtain ⟨kh,w,B,ck,bad⟩ := (read _).mp m
  have prev : ∀ l, M.mem l k → ∀ u A, Cell_d D l u A → Includes_d D l A :=
    fun _ lk _ _ cl => Classical.byContradiction fun h =>
      min _ ((read _).mpr ⟨st.down kh lk,_,_,cl,h⟩) lk
  apply bad
  intro i ik
  rcases limit_or_next Z (st.ord.mem kh) ik with lim|⟨t',s⟩
  · exact limit st kh lim ck prev _ ik
  exact successor st kh s ck prev _ ik

end Initial

end InfinitaryCombinatorics.Jensen.MorassTwo
