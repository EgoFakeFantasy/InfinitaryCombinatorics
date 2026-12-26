import MorassTwoAncestors

/-! # Internal chains of ancestors at limit levels

The limit width injects into a set of pairwise comparable paths.
This direction needs neither cardinal regularity nor choice. In the
other direction the existing branch construction appends a top row.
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


theoremₛ Ancestors_d.inj (hp : Ancestors_d D θ z p) (hq : Ancestors_d D θ c p)
    (st : Stage Z D H) (th : M.mem θ H) (lim : M.IsLimitOrdinal θ)
    (o : M.IsOrdinal w) (zw : M.mem z w) (cw : M.mem c w) : z = c := by
  rcases o.compare_eq_l Z.1 zw cw with eq|zc|cz
  · exact eq
  · exact (hp.1.ne (hp.below hq st th lim zc) Z rfl).elim
  exact (hq.1.ne (hq.below hp st th lim cz) Z rfl).elim

theoremₛ ancestor_chain (st : Stage Z D H) (th : M.mem θ H)
    (lim : M.IsLimitOrdinal θ) (ct : Cell_d D θ w A) :
    ∃ Q, Chain_d D θ Q ∧ M.CardinalLessOrEqual (pairs Z) w Q := by
  let I := pairs Z
  have ow := (st.row th ct).1
  obtain ⟨W,paths⟩ := path_set Z D θ
  obtainₛ Q, read := ⟪p ∈ W | ∃ z ∈ w, Ancestors_d(D,θ,z,p)⟫
  obtainₛ (point) F, fn, entry := ⟪z ∈ w ↦ p ∈ Q | Ancestors_d(D,θ,z,p)⟫ using I
  case value =>
    intro z zw
    obtain ⟨p,r⟩ := Ancestors_d.make st th (z := z) ⟨_,_,ct,zw⟩
    exact ⟨p,(read _).mpr ⟨(paths _).mpr r.1,z,zw,r⟩,r,fun _ t => r.eq t st th⟩
  refine ⟨Q,⟨?_,?_,?_⟩,F,fn,?_⟩
  · obtain ⟨z,zw⟩ := (st.row th ct).2.1
    obtain ⟨p,m,_⟩ := fn.2.2 _ zw
    exact ⟨p,m⟩
  · exact fun _ h => (paths _).mp ((read _).mp h).1
  · intro p m q n
    obtain ⟨_,z,zw,hp⟩ := (read _).mp m
    obtain ⟨_,c,cw,hq⟩ := (read _).mp n
    rcases ow.compare_eq_l Z.1 zw cw with rfl|zc|cz
    · exact .inl (hp.eq hq st th)
    · exact .inr (.inl (hp.below hq st th lim zc))
    exact .inr (.inr (hq.below hp st th lim cz))
  intro z c p m n
  obtain ⟨zw,hp⟩ := (entry _ _).mp m
  obtain ⟨cw,hq⟩ := (entry _ _).mp n
  exact hp.inj hq st th lim ow zw cw

theoremₛ large_chain (base : Base Z ω θ) (hu : M.IsHartogsNumber (pairs Z) μ θ)
    (s : Simplified_d (pairs Z) θ μ D) :
    ∃ Q, Chain_d D θ Q ∧ ¬ M.CardinalLessOrEqual (pairs Z) Q θ := by
  obtain ⟨⟨H,sc,d⟩,_,A,ct⟩ := s
  have st : Stage Z D H := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) base.ord sc,d⟩
  obtain ⟨Q,p,i⟩ := ancestor_chain st sc.predecessor_mem base.lim ct
  obtain ⟨m,next⟩ := base.next hu
  exact ⟨Q,p,fun l => (few_mem Z m).strict next.reg.isCardinal (smaller Z i l)⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
