import Formalizations.CHBracket.LiftSignals

/-!
# Passing from the prefix tests to closed ground relations

At every precision it is enough to have a dense collection of
refinements certifying one suitable finite test. The passage to the
limit uses completeness of the first lift for countably many meets.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

open Forcing.Boolean
variable {B : Type} [CompleteBooleanAlgebra B]

def touch (v : Signal B) (F : Set Z) (n : ℕ) :=
  solid fun o => ∃ a ∈ F, Close n a (pointAt v o)

theorem touches {v : Signal B} {F : Set Z} (cl : IsClosed F) :
    (⨅ n, touch v F n) ≤ within v F := by
  refine le_solid fun o e => by_contra fun bad => ?_
  obtain ⟨n,h⟩ := Close.inside (cl.isOpen_compl.mem_nhds bad)
  have k := o.mono e (iInf_le (touch v F) n)
  have away : touch v F n ≤ (nearZ v (pointAt v o) n)ᶜ := by
    refine solid_le fun t u => (t.compl _).mpr fun b => ?_
    obtain ⟨a,ha,l⟩ := u
    exact h a (((nearZ_iff _ _ _ _).mp b).trans l.symm) ha
  exact (o.compl _).mp (o.mono k away) ((nearZ_iff _ _ _ _).mpr (.refl _ _))

def touchPair (v : Signal B) (r : Bits B) (F : Set (X × Z)) (n : ℕ) :=
  solid fun o => ∃ z ∈ F, Agree n z.1 (realAt r o) ∧ Close n z.2 (pointAt v o)

theorem touches_pair {v : Signal B} {r : Bits B} {F : Set (X × Z)} (cl : IsClosed F) :
    (⨅ n, touchPair v r F n) ≤ meetsGraph v r F := by
  refine le_solid fun o e => by_contra fun bad => ?_
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp (cl.isOpen_compl.mem_nhds bad)
  obtain ⟨j,u⟩ := Agree.inside hU
  obtain ⟨k,w⟩ := Close.inside hV
  let n := max j k
  have l := o.mono e (iInf_le (touchPair v r F) n)
  have away : touchPair v r F n ≤ (nearX r (realAt r o) j ⊓ nearZ v (pointAt v o) k)ᶜ := by
    refine solid_le fun t h => (t.compl _).mpr fun b => ?_
    obtain ⟨a,ha,c,d⟩ := h
    obtain ⟨x,y⟩ := (t.inf _ _).mp b
    exact sub (a := a) ⟨u _ (((nearX_iff _ _ _ _).mp x).trans
      (c.symm.shorten (le_max_left _ _))),w _ (((nearZ_iff _ _ _ _).mp y).trans
      (d.symm.shorten (le_max_right _ _)))⟩ ha
  exact (o.compl _).mp (o.mono l away) ((o.inf _ _).mpr
    ⟨(nearX_iff _ _ _ _).mpr (.refl _ _),(nearZ_iff _ _ _ _).mpr (.refl _ _)⟩)

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

class ClosedEvents (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  touch : ∀ F n, M.Allows (fun v : Signal (Cubical.B κ) => Cubical.touch v F n)
  pair : ∀ (v : Signal (Cubical.B κ)) F n,
    M.Allows (fun r : Bits (Cubical.B κ) => touchPair v r F n)

theorem closedEvents [HasHulls κ] : ∀ᶠ N in fine M.inaccessible, N.ClosedEvents (κ := κ) := by
  have p : #(Set Z) < κ := by rw [mk_set]; exact M.limit.isStrongPrelimit M.z_size
  have q : #(Set (X × Z)) < κ := by
    rw [mk_set]; exact M.limit.isStrongPrelimit (M.prod_small M.x_size M.z_size)
  have n := (mk_nat.trans_lt M.unc).le
  have first : ∀ᶠ N in fine M.inaccessible,
      ∀ F k, N.Allows (fun v : Signal (Cubical.B κ) => touch v F k) :=
    fine_all _ p.le fun _ => fine_all _ n fun _ => fine_map _ M.signal_size _
  have second : ∀ᶠ N in fine M.inaccessible,
      ∀ (v : Signal (Cubical.B κ)) F k, N.Allows (fun r => touchPair v r F k) :=
    fine_all _ M.signal_size fun _ => fine_all _ q.le fun _ => fine_all _ n fun _ =>
      fine_map _ M.bits_size _
  exact (first.and second).mono fun _ e => ⟨e.1,e.2⟩

variable [M.Prepared] [M.Basic]

theorem inf_lift {Y : Type} [Countable Y] (v : Y → Stage κ → Cubical.B κ)
    (good : ∀ j, M.Good (v j)) :
    M.H (fun i => ⨅ j, v j i) = ⨅ j, M.H (v j) :=
  M.presentation.meet v fun j => M.exactOn (good j)

omit [M.Basic] in
theorem lift_and {r : M.Star} {v w : Stage κ → Cubical.B κ}
    (a : cone r ≤ M.H v) (b : cone r ≤ M.H w) :
    cone r ≤ M.H (fun i => v i ⊓ w i) :=
  (le_inf a b).trans_eq (map_inf M.H v w).symm

theorem closed_label [M.Signals] [M.ClosedEvents] {p q : M.Star} (K : Coordinates M.Later) (l : q ≤ p)
    {F : Set Z} (cl : IsClosed F) (inside : ∀ x y, K.view (liftAddr l x y) ∈ F) :
    cone q ≤ M.H (fun i => within (M.label p K i) F) := by
  let v (n : ℕ) (i) := touch (M.label p K i) F n
  refine le_trans (b := M.H (fun i => ⨅ n, v n i)) ?_
    (M.respects (Eventually.of_forall fun _ => touches cl))
  rw [M.inf_lift v (fun n => ClosedEvents.touch F n (M.label_good p K))]
  refine le_iInf fun n => cone_le_of_dense fun r u => ?_
  obtain ⟨t,k,h⟩ := Family.locate K (u.trans l) default default n
  have mem : K.view (liftAddr (u.trans l) default default) ∈ F := by
    rw [lift_comp u l]
    exact inside _ _
  exact ⟨t,k,(M.local_label K _ _ _ h).trans (M.respects
    (Eventually.of_forall fun _ => solid_mono fun _ e => ⟨_,mem,e⟩))⟩

def selector (K : Coordinates M.Later) (i : Stage κ) : Bits (Cubical.B κ) :=
  (M.label ⊤ K i).1

theorem selector_good [M.Signals] (K : Coordinates M.Later) : M.Good (M.selector K) :=
  Signals.bits (M.bitRow ⊤ ⊥) (M.bit_good ⊤ ⊥)

omit [M.Prepared] [M.Basic] in
theorem top_addr (q : M.Star) (x y) :
    liftAddr (le_top : q ≤ (⊤ : M.Star)) x y = (q.tail x).f y :=
  apply_pull (tail_mono (le_top : q ≤ (⊤ : M.Star)) x) y

theorem local_selector (K : Coordinates M.Later) (q : M.Star) (a : X) (n : ℕ)
    (h : ∀ x y, Agree n a ((q.tail x).f y ⊥)) :
    cone q ≤ M.H (fun i => nearX (M.selector K i) a n) := by
  have first (k : Fin n) : ∀ᶠ i in M.U,
      cone (M.sample q i) ≤ digit (M.selector K i k.val) (a k.val) :=
    (M.read q (M.good_digit (a k.val) (M.bit_good ⊤ ⊥ k.val))).mp
      (M.bit_at (le_top : q ≤ (⊤ : M.Star)) ⊥ k.val (a k.val)
      (fun x y => by rw [M.top_addr]; exact (h x y _ k.isLt).symm))
  apply M.write
  filter_upwards [M.all_countable first] with i e
  exact le_solid fun o l k hk => ((digit_iff _ o _ _).mp (o.mono l (e ⟨k,hk⟩))).symm

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
