import MorassRowCases

/-! # Synchronizing visits along a limit prefix

Closed predecessor levels give a last visit below any fixed
bound. For nested lower marks, the least bound which has seen all
of them must itself be a common level of visits. No cofinality
assumption on the prefix is needed.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate VisitsAt_d / visitsAt_m (G h y j) in M :=
  ⟪∃ a, Incoming_d(G,j,a,h,y)⟫

set_predicate Until_d / untilMorass_m (j s) in M :=
  ⟪Same_d(j,s) ∨ j ∈ s⟫

set_predicate ClosedVisits_d / closedVisits_m (G h) in M :=
  ⟪∀ y, ∀ s ∈ h, ∀ i ∈ h, Until_d(i,s) → VisitsAt_d(G,h,y,i) →
    ∃ j ∈ h, Until_d(j,s) ∧ VisitsAt_d(G,h,y,j) ∧
      ∀ l ∈ h, Until_d(l,s) → VisitsAt_d(G,h,y,l) → Until_d(l,j)⟫

set_predicate SeenBy_d / seenByMorass_m (G i h g x s) in M :=
  ⟪∀ t ∈ x, ∀ z, rd_entry0_sat_l(t,z,g) →
    ∃ j ∈ h, i ∈ j ∧ Until_d(j,s) ∧ VisitsAt_d(G,h,z,j)⟫

set_predicate CommonVisit_d / commonVisit_m (G h g x j) in M :=
  ⟪∀ t ∈ x, ∀ z, rd_entry0_sat_l(t,z,g) → VisitsAt_d(G,h,z,j)⟫

theoremₛ Branching_d.lower_visit (branch : Branching_d G h)
    (ih : M.mem i h) (jh : M.mem j h) (ij : M.mem i j) (m : Recorded_d G i h g)
    (ut : M.mem u t) (uw : Rd_entry_d u w g) (tz : Rd_entry_d t z g)
    (d : VisitsAt_d G h z j) : VisitsAt_d G h w j := by
  obtain ⟨a,f,mf,az⟩ := d
  obtain ⟨_,_,_,read⟩ := branch _ ih _ jh ij _ _ _ _ _ m mf tz az
  obtain ⟨b,_,bw⟩ := read _ ut _ uw
  exact ⟨b,f,mf,bw⟩

theoremₛ ClosedVisits_d.common (closed : ClosedVisits_d G h)
    (Z : M.Models ZF) (oh : M.IsOrdinal h) (ox : M.IsOrdinal x)
    (branch : Branching_d G h) (ih : M.mem i h)
    (m : Recorded_d G i h g) (fn : SingleValued_d g)
    (sh : M.mem s h) (seen : SeenBy_d G i h g x s)
    (tx : M.mem t x) (tz : Rd_entry_d t z g)
    (least : ∀ l, M.mem l s → ¬ SeenBy_d G i h g x l) :
    M.mem i s ∧ VisitsAt_d G h z s := by
  obtain ⟨j,jh,ij,js,v⟩ := seen _ tx _ tz
  obtain ⟨l,lh,ls,vl,last⟩ := closed _ _ sh _ jh js v
  have il : M.mem i l := by
    rcases last _ jh js v with rfl|jl
    · exact ij
    exact (oh.mem lh).transitive _ jl _ ij
  rcases ls with rfl|ls
  · exact ⟨il,vl⟩
  exfalso
  apply least l ls
  intro u ux w uw
  rcases ox.compare_eq_l Z.1 ux tx with rfl|ut|tu
  · obtain rfl := fn _ _ _ uw tz
    exact ⟨l,lh,il,.inl rfl,vl⟩
  · exact ⟨l,lh,il,.inl rfl,branch.lower_visit ih lh il m ut uw tz vl⟩
  obtain ⟨r,rh,ir,rs,vr⟩ := seen _ ux _ uw
  exact ⟨r,rh,ir,last _ rh rs (branch.lower_visit ih rh ir m tu tz uw vr),vr⟩

theoremₛ ClosedVisits_d.synchronize (closed : ClosedVisits_d G h)
    (Z : M.Models ZF) (oh : M.IsOrdinal h) (ox : M.IsOrdinal x)
    (ne : ∃ t, M.mem t x) (law : NodeLaws_d G h) (branch : Branching_d G h)
    (ih : M.mem i h) (m : Recorded_d G i h g) (xy : Rd_entry_d x y g)
    (fn : SingleValued_d g) (none : ¬ Delayed_d G h i g x) :
    ∃ s, M.mem s h ∧ M.mem i s ∧ CommonVisit_d G h g x s := by
  obtainₛ A,read := ⟪s ∈ h | SeenBy_d(G,i,h,g,x,s)⟫
  have hit : ∃ s, M.mem s A := by
    apply Classical.byContradiction
    intro nil
    apply none
    intro s sh
    apply Classical.byContradiction
    intro some
    refine nil ⟨s,(read _).mpr ⟨sh,?_⟩⟩
    intro t tx z tz
    apply Classical.byContradiction
    intro no
    exact some ⟨t,tx,z,tz,fun j jh ij js e => no ⟨j,jh,ij,js,e⟩⟩
  obtain ⟨s,sa,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) hit
  obtain ⟨sh,seen⟩ := (read s).mp sa
  have least (l) (ls : M.mem l s) (b : SeenBy_d G i h g x l) : False :=
    min l ((read _).mpr ⟨oh.transitive _ sh _ ls,b⟩) ls
  obtain ⟨t,tx⟩ := ne
  obtain ⟨z,_,tz⟩ := (law.1 _ ih _ _ _ m xy _ tx).1
  exact ⟨s,sh,(closed.common Z oh ox branch ih m fn sh seen tx tz least).1,
    fun _ ux _ uw => (closed.common Z oh ox branch ih m fn sh seen ux uw least).2⟩

end InfinitaryCombinatorics.Jensen.Morass
