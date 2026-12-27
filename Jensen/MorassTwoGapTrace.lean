import MorassTwoArrowGaps
import MorassTwoMarks

/-! # Tracing gaps back through an ordinary diagram

An immediate arrow can only jump at the pivot. At a limit a gap
reflects to an earlier factor, independently of the factorization
at that level. Use directedness for the skipped point, then the
uniqueness of its upper neighbour's ancestor.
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


theoremₛ Shift.gap_iff (q : Shift M c a b f) (Z : M.Models ZF)
    {x : M.Domain} : ArrowGap_d f x ↔ x = c := by
  obtain ⟨y,cy,ya⟩ := q.move
  constructor
  · rintro ⟨z,xz,t,tz,p⟩
    have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
    rcases q.oa.compare_eq_l Z.1 (q.arr.fn.bound_l xz).1 q.ca with h|xc|cx
    · exact h
    · obtain rfl := q.arr.eq (q.fix _ xc) xz
      exact (ir _ (p _ tz _ (q.fix _ ((q.oa.mem q.ca).transitive _ xc _ tz)))).elim
    have tb := q.ob.transitive _ (q.arr.fn.bound_l xz).2 _ tz
    obtain ⟨u,ut⟩ := q.onto _ tb (fun l => ya (q.oa.transitive _ l _ (p _ cx _ cy)))
    exact (ir _ (p _ ((q.arr.strict ut xz).mpr tz) _ ut)).elim
  intro h
  subst x
  have z := q.ob.mem (q.arr.fn.bound_l cy).2
  have ca : M.mem c y := by
    rcases q.ob.compare_eq_l Z.1 q.ab (q.arr.fn.bound_l cy).2 with e|l|l
    · exact e ▸ q.ca
    · exact z.transitive _ l _ q.ca
    exact (ya l).elim
  exact ⟨y,cy,c,ca,fun _ l _ h => q.arr.eq (q.fix _ l) h ▸ l⟩

theoremₛ ArrowGap_d.adjacent (gap : ArrowGap_d f x) (st : Stage Z D N)
    (jn : M.mem j N) (s : M.SuccessorOf j i) (p : Map_d D i j f) : Critical_d D i x := by
  obtain ⟨_,_,ci⟩ := st.cell (st.down jn p.1)
  obtain ⟨_,_,cj⟩ := st.cell jn
  obtain ⟨_,q⟩ := split_index st jn s ci
  obtain ⟨_,_,r⟩ := q.branches st jn s ci cj
  rcases r.only _ p with rfl|rfl
  · exact (gap.not_fixed Z (st.arrow jn ci cj p) r.shift.oa r.fix).elim
  obtain rfl := (r.shift.gap_iff Z).mp gap
  obtain ⟨_,e,l⟩ := r.shift.move
  exact ⟨_,_,_,_,_,s,ci,r.shift.ca,p,r.shift.fix,e,l⟩

theoremₛ ArrowGap_d.earlier (gap : ArrowGap_d f x) (st : Stage Z D N)
    (jn : M.mem j N) (lim : M.IsLimitOrdinal j) (m : Map_d D i j f) :
    ∃ k, M.mem i k ∧ M.mem k j ∧
      ∀ p q, Map_d D i k p → Map_d D k j q → Product_d p q f → ArrowGap_d p x := by
  obtain ⟨y,xy,t,ty,prior⟩ := gap
  obtain ⟨w,A,cj⟩ := st.cell jn
  have yt := st.point jn cj (st.bounds jn m xy).2
  have tw := (st.row jn cj).1.transitive _ yt _ ty
  obtain ⟨_,g,n,e⟩ := st.reaches jn _ m.1 _ ⟨_,_,cj,tw⟩
  obtain ⟨k,kj,ik,v,B,h,r,s,ck,kh,ir,is',pr,ps⟩ :=
    (st.row jn cj).directed lim m.1 (st.entry jn cj m) (st.entry jn cj n)
  have a : Map_d D i k r := ⟨ik,_,_,ck,ir⟩
  have b : Map_d D k j h := ⟨kj,_,_,cj,kh⟩
  obtain ⟨z,xz,zy⟩ := st.mid jn a b m pr xy
  obtain ⟨u,_,ut⟩ := st.mid jn (show Map_d D i k s from ⟨ik,_,_,ck,is'⟩) b n ps e
  have kn := st.down jn kj
  have l : ArrowGap_d r x := by
    refine ⟨z,xz,u,(st.strict jn b ut zy).mpr ty,?_⟩
    intro d dx w' dw
    obtain ⟨_,wz⟩ := st.get jn b (st.bounds kn a dw).2
    exact (st.strict jn b wz ut).mpr (prior _ dx _ (pr _ _ _ dw wz))
  refine ⟨k,ik,kj,?_⟩
  intro p q u v d
  obtain ⟨_,xz',zy'⟩ := st.mid jn u v m d xy
  obtain rfl := st.uniq jn ⟨_,b,zy⟩ ⟨_,v,zy'⟩
  exact l.transfer st kn a u xz xz'

end InfinitaryCombinatorics.Jensen.MorassTwo
