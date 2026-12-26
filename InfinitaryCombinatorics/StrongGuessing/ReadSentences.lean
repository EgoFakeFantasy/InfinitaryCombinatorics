import InfinitaryCombinatorics.StrongGuessing.ReadRows
import InfinitaryCombinatorics.StrongGuessing.Relations
import InfinitaryCombinatorics.StrongGuessing.NativeOstaszewski

/-! # Full and constructible readings of Ostaszewski square

The inner statement ranges over ordinal pairs. The predecessor
and the successor are computed in L, and the row graph and
target family each have one constructible code.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.StrongGuessing
open InfinitaryCombinatorics.Jensen.StrongGuessing

universe u v

open YesMetaZFC.Model.SmallGraph
namespace Universe
variable {α β θ δ : Ordinal.{u}} {κ : Cardinal.{u}}
variable {a : α.ToType → Set θ.ToType} {b : θ.ToType → Set θ.ToType}


def OstaszewskiInL (α θ : Ordinal.{u}) : Prop :=
  ∃ b : θ.ToType → Set θ.ToType,
    L_d (M := V) (sequence b) ∧ ShortClubs α b ∧
      Ordinals.JointGuesses α RelationInL SubsetInL b

theorem ostaszewski_in_L_iff (α θ : Ordinal.{u}) [NoMaxOrder θ.ToType] :
    Exists_d (pairs innerZF) (inner.val α) (inner.val θ) ↔ OstaszewskiInL α θ := by
  have reps : (inner.Represented (θ := θ)) = (fun b => L_d (M := V) (sequence b)) :=
    funext fun b => propext (represented_iff b)
  have tests : (inner.HasRelation (α := α) (θ := θ)) = RelationInL :=
    funext fun a => propext (inner_relation_iff a)
  rw [inner.built_in_iff,reps,tests,subsets_in_L,OstaszewskiInL]

theorem ostaszewski_statement_in_L_iff :
    V.{u}.SatisfiesSentence (Jensen.Thinning.inL Jensen.StrongGuessing.statement) ↔
      ∀ α θ : Ordinal.{u}, InfiniteCardinalInL α → omega0 < α → SuccessorInL α θ →
        OstaszewskiInL α θ := by
  rw [relativized_iff,Jensen.StrongGuessing.statement_iff innerZF]
  constructor
  · intro h α θ c u s
    let _inst := inner.noMax (successor_regular_in_L c s).base.lim
    exact (ostaszewski_in_L_iff α θ).mp
      (h _ _ _ inner.omega ⟨((infinite_iff _).mpr c).1,inner.into u⟩ ((successor_iff _ _).mpr s))
  intro h w k t hw hk ht
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨α,rfl⟩ := inner_ordinals hk.1.1
  obtain ⟨θ,rfl⟩ := inner_ordinals ht.1
  have u := inner.lt.mp hk.2
  have c := (infinite_iff α).mp ⟨hk.1,ZF.exists_inclusionInjection innerZF (pairs innerZF)
    (inner.le.mpr u.le)⟩
  have s := (successor_iff _ _).mp ht
  let _inst := inner.noMax (successor_regular_in_L c s).base.lim
  exact (ostaszewski_in_L_iff _ _).mpr (h α θ c u s)

theorem full_ostaszewski_iff (hk : ℵ₀ ≤ κ) :
    Exists_d (pairs zf) (ordinals.val κ.ord) (ordinals.val (Order.succ κ).ord) ↔
      OstaszewskiSquare κ := by
  let _inst := Cardinal.noMaxOrder (hk.trans (Order.le_succ _))
  rw [ordinals.built_in_iff]
  constructor
  · rintro ⟨C,_,s,h⟩
    exact ⟨C,⟨s.1,s.2⟩,fun t => h _ (full_relation t.sets) t.cofinal _
      (full_subset t.club) t.closed⟩
  rintro ⟨C,s,h⟩
  exact ⟨C,represents C,⟨s.clubs,s.short⟩,fun a _ co d _ c => h ⟨a,co,d,c⟩⟩

theorem ostaszewski_statement_iff :
    V.{u}.SatisfiesSentence Jensen.StrongGuessing.statement ↔
      ∀ κ : Cardinal.{u}, ℵ₀ < κ → OstaszewskiSquare κ := by
  rw [Jensen.StrongGuessing.statement_iff zf]
  constructor
  · intro h κ hk
    exact (full_ostaszewski_iff hk.le).mp (h _ _ _ ordinals.omega
      ⟨ordinals.cardinal _,ordinals.into (omega0_lt_ord.mpr hk)⟩ (hartogs κ))
  intro h w k t hw hk ht
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨κ,rfl⟩ := initial hk.1
  have unc := omega0_lt_ord.mp (ordinals.lt.mp hk.2)
  exact (unique_hartogs ht (hartogs κ)).symm ▸ (full_ostaszewski_iff unc.le).mpr (h κ unc)

open InfinitaryCombinatorics.DoddJensen

theorem successor_power_iff {P : V.{u}.Domain} (p : V.IsPowerSetOf P (ordinals.val κ.ord)) :
    V.Equinumerous (pairs zf) P (ordinals.val (Order.succ κ).ord) ↔ 2 ^ κ = Order.succ κ := by
  rw [(Presents.powerset p).equinumerous_iff (Presents.ordinal _),mk_set,mk_ord_toType,mk_ord_toType]

theorem ostaszewski_localStatement_iff :
    V.{u}.SatisfiesSentence Jensen.StrongGuessing.localStatement ↔
      ∀ κ : Cardinal.{u}, ℵ₀ < κ → 2 ^ κ = Order.succ κ → JensenSquare κ →
        OstaszewskiSquare κ := by
  rw [Jensen.StrongGuessing.localStatement_iff zf]
  constructor
  · intro h κ hk ch sq
    obtain ⟨P,p⟩ := ZF.exists_powerSet zf (ordinals.val κ.ord)
    exact (full_ostaszewski_iff hk.le).mp (h _ _ _ P ordinals.omega
      ⟨ordinals.cardinal _,ordinals.into (omega0_lt_ord.mpr hk)⟩ (hartogs κ) p
      ((successor_power_iff p).mpr ch) ((holds_iff_ranked zf (ordinals.ordinal _)
        (ordinals.ordinal _)).mp ((jensenSquare_iff κ).mp sq)))
  intro h w k t P hw hk ht p ch sq
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨κ,rfl⟩ := initial hk.1
  obtain rfl := unique_hartogs ht (hartogs κ)
  have unc := omega0_lt_ord.mp (ordinals.lt.mp hk.2)
  exact (full_ostaszewski_iff unc.le).mpr (h κ unc ((successor_power_iff p).mp ch)
    ((jensenSquare_iff κ).mpr ((holds_iff_ranked zf (ordinals.ordinal _) ht.1).mpr sq)))

end Universe

end InfinitaryCombinatorics.Constructible
