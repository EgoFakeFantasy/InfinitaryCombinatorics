import InfinitaryCombinatorics.Constructible.MorassTwoTrackClosure

/-! # Prescribing the entire gap set of an entrance

One preliminary extension provides two rows below the endpoint.
Begin with the inclusion arrow at that endpoint and use the old
installation theorem once the internal recursion has finished.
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

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

theoremₛ Tower_d.prescribe (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (root : Rooted_d U H) (ia : M.mem i a) (two : TwoLevels_d a)
    (labels : EntranceLabels_d D i X) :
    ∃ E K T L k b t, Le_d j k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U j E T ∧ Map_d E i b t ∧ ExactCuts_d X t := by
  have st := (src.upper base.ord).low
  have an' := src.2.1.predecessor_mem
  have in' := st.down an' ia
  obtain ⟨_,_,ci⟩ := st.cell in'
  obtain ⟨_,_,ca⟩ := st.cell an'
  obtain ⟨s,leg,fix⟩ := st.fixed_map (Initial.inclusions st) an' ia ci
  by_cases done' : ExactCuts_d X s
  · exact ⟨D,N,U,H,j,a,s,.inl rfl,src,Keeps_d.ident D U j,leg,done'⟩
  have safe : Within_d X s :=
    fun _ g => (g.not_fixed Z (st.arrow an' ci ca leg) (st.row in' ci).1 fix).elim
  have start : Outstanding_d i X j D U a s :=
    ⟨src.2.2.2.2.2.2.2.1,two,labels,leg,safe,safe.pending done'⟩
  obtain ⟨_,_,_,_,_,_,_,_,jk,d,p,q,e⟩ := src.finish_track base root start
  exact ⟨_,_,_,_,_,_,_,.inr jk,d,p,(growingMap_iff.mp q).dst,e⟩

theoremₛ Tower_d.arbitrary_cut_set (src : Tower_d (pairs Z) κ D N U H j a) (base : Base Z ω κ)
    (root : Rooted_d U H) (ia : M.mem i a) (labels : EntranceLabels_d D i X) :
    ∃ E K T L k b t, M.mem j k ∧ Tower_d (pairs Z) κ E K T L k b ∧
      Keeps_d D U j E T ∧ Map_d E i b t ∧ ExactCuts_d X t := by
  have st := (src.upper base.ord).low
  have an' := src.2.1.predecessor_mem
  obtain ⟨_,m⟩ := Initial.some_map st an' ia
  obtain ⟨_,_,_,_,_,_,step⟩ := src.step base m
  have kept := step.keeps src
  have cp : LowerCopy Z D _ N := ⟨st.ord,(kept.copies src).1⟩
  have mid := step.2.2.2
  have ab := step.1.1
  have ib := (base.ord.mem mid.1).transitive _ ab _ ia
  have jh := src.2.2.2.2.2.1.predecessor_mem
  have r := kept.1.rooted root Z src.2.2.2.2.1 jh mid.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,hk,last,p,t,gaps⟩ := mid.prescribe base r ib ⟨_,ab,_,ia⟩
    (fun _ x => cp.label (st.down an' ia) (labels _ x))
  exact ⟨_,_,_,_,_,_,_,hk.below (last.at_index base.ord).ord jh,last,
    kept.compose p (mid.at_index base.ord) (.inr jh),t,gaps⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
