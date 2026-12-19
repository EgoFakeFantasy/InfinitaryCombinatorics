import MorassLimitSources
import MorassEndRule
import MorassComparisonTop

/-! # Reduction for the canonical chart system

All proper initial parts are live by the maximal-mark construction.
At a noncofinal final mark the test in MorassEndRule suffices.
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

theoremₛ SegmentTable_d.demand (tab : SegmentTable_d (pairs Z) ω κ θ D G)
    (rows : NodeRows Z κ θ D) (hw : M.IsOmega ω)
    (cov : SegmentCoverage_d (pairs Z) ω κ θ D) (lim : M.IsLimitOrdinal h)
    (zo : M.IsOrdinal z) (len : MarkLength_d D h z) (last : LastMarkRule_d D G h) :
    RowDemand_d G h z := by
  by_cases bad : ∃ y, M.mem y z ∧ ¬ CofinalNode_d G h y
  · obtain ⟨y,yz,no⟩ := bad
    have m := (len _).mp yz
    have max : ∀ t, Rd_entry_d h t D → ¬ M.mem y t := by
      intro t n yt
      have k := tab.live_part hw lim (zo.mem ((len _).mpr n))
        (fun a at' => ⟨(rows.rows.1 _ _ n).2 _ at',cov.2.1 _ _ n _ at'⟩)
      exact no (k.2 _ yt).1
    have sy : M.SuccessorOf z y := by
      intro t
      constructor
      · intro tz
        rcases zo.compare_eq_l Z.1 tz yz with e|l|l
        · exact .inr (e ▸ fun _ => Iff.rfl)
        · exact .inl l
        exact (max t ((len _).mp tz) l).elim
      rintro (m'|same)
      · exact zo.transitive _ yz _ m'
      exact (Z.1.eq_of_same_members t y same).symm ▸ yz
    exact .inr ⟨y,sy,tab.live_part hw lim (zo.mem yz) (fun t ty =>
      ⟨(rows.rows.1 _ _ m).2 _ ty,cov.2.1 _ _ m _ ty⟩),
      (last _ m max no).cut rows tab (tab.node_laws rows hw lim.1)⟩
  refine .inl (tab.live_part hw lim zo ?_)
  intro y yz
  exact ⟨(len _).mp yz,tab.frequent rows (Classical.byContradiction fun no => bad ⟨y,yz,no⟩)⟩

theoremₛ SegmentTable_d.assemble (tab : SegmentTable_d (pairs Z) ω κ θ D G)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (sys : SegmentSystem_d (pairs Z) ω κ θ D R) (lim : LimitSources_d D)
    (endpoints : ∀ h, M.mem h κ → M.IsLimitOrdinal h → LastMarkRule_d D G h) :
    Exists_d (pairs Z) κ θ := by
  have rows : NodeRows Z κ θ D := ⟨base.ord,ht.1,(base.next ht).1,sys.1⟩
  obtain ⟨B,read,all⟩ := rows.lengths
  refine ComparisonSystem_d.complete (B := B) (G := G)
    ⟨?_,?_,tab.branching rows base.hw base.ord,tab.top base ht sys⟩ base ht
  · rintro i _ x j y ⟨f,m,e⟩
    have n := (tab.restrict rows m e).1
    exact ⟨lim _ _ n,fun z p => (((read _ _).mp p).2.2 _).mpr n⟩
  intro h hk hl
  obtain ⟨z,zk,m,len⟩ := all _ hk
  exact ⟨tab.branching rows base.hw hl.1,tab.node_laws rows base.hw hl.1,
    tab.agreement rows base.hw h,z,zk,m,tab.demand rows base.hw sys.2.2.1 hl
      (base.ord.mem zk) len (endpoints h hk hl)⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate EndAssembly_d / endAssembly_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ D R G, SegmentSystem_d(ω,κ,θ,D,R) ∧ LimitSources_d(D) ∧
      SegmentTable_d(ω,κ,θ,D,G) ∧ Branching_d(G,κ) ∧ NodeLine_d(G,κ,θ) ∧
      ((∀ h ∈ κ, Formula.satisfies_isLimitOrdinal_iff(h) → LastMarkRule_d(D,G,h)) →
        Exists_d(κ,θ))⟫

def endAssembly : Sentence := ⟨endAssembly_m,endAssembly_m_freeClosed⟩

theoremₛ endAssembly_models (H : M.Models ZFL) : M.SatisfiesSentence endAssembly := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (endAssembly_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z (H.2 _ .constructible),hw,wk,reg⟩
  obtain ⟨D,R,sys,lim⟩ := limit_segments H base ht
  have rows : NodeRows Z κ θ D := ⟨base.ord,ht.1,(base.next ht).1,sys.1⟩
  obtain ⟨G,tab⟩ := rows.table ω
  exact ⟨D,R,G,sys,lim,tab,tab.branching rows hw base.ord,tab.top base ht sys,
    tab.assemble base ht sys lim⟩

theoremₛ endAssembly_derives : Derives ZFL endAssembly :=
  of_models (.zf .extensionality) fun _ => endAssembly_models

theoremₛ endAssembly_in_L_derives : Derives ZF (inL endAssembly) :=
  in_L _ fun _ => endAssembly_models

end InfinitaryCombinatorics.Jensen.Morass
