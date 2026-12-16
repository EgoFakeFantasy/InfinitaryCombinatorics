import InfinitaryCombinatorics.PCF.Sh805.MovingTriangleSupply
import InfinitaryCombinatorics.PCF.Sh805.StationaryJointScreens

/-!
# A low signal for a missing positive test
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

noncomputable section

def gateSignal (V : X → Ideal A) (Z : Set X) (i : A) (x : X) : Ideal A := by
  classical
  exact if x ∈ Z then V x else Ideal.excludePoint i

theorem gateSignal.eq_of_mem (hx : x ∈ Z) :
    gateSignal V Z i x = V x := by
  classical
  exact if_pos hx

theorem gateSignal.eq_of_not_mem (hx : x ∉ Z) :
    gateSignal V Z i x = Ideal.excludePoint i := by
  classical
  exact if_neg hx

theorem gateSignal.ultra (hu : ∀ x, (V x).IsUltrafilterDual)
    (Z : Set X) (i : A) (x : X) : (gateSignal V Z i x).IsUltrafilterDual := by
  by_cases hx : x ∈ Z
  · rw [gateSignal.eq_of_mem hx]; exact hu x
  rw [gateSignal.eq_of_not_mem hx]
  exact Ideal.excludePoint_isUltrafilterDual _

end

end InfinitaryCombinatorics.PCF

/-!
# Positive tests at every input without changing the chosen sum
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem gateSignal.positive
    (hi : i ∈ B τ) (hh : ∀ x ∈ Z, (V x).Eventually (· ∈ (B τ))) (x : X) :
    (gateSignal V Z i x).Eventually (· ∈ (B τ)) := by
  by_cases hx : x ∈ Z
  · rw [gateSignal.eq_of_mem hx]; exact hh x hx
  rw [gateSignal.eq_of_not_mem hx]
  exact not_not.mpr hi

theorem gateSignal.restrict_sum (D : Ideal X) (V : X → Ideal A)
    (i : A) (hz : D.Eventually (· ∈ Z)) : D.fubini (gateSignal V Z i) = D.fubini V := by
  apply Ideal.ext
  intro S
  change D.Eventually (fun x => (gateSignal V Z i x).Small S) ↔
    D.Eventually fun x => (V x).Small S
  constructor
  · intro hh
    exact D.eventually_mono (D.eventually_and hh hz) fun x hx =>
      (gateSignal.eq_of_mem hx.2 (V := V) (i := i)) ▸ hx.1
  intro hh
  refine D.eventually_mono (D.eventually_and hh hz) fun x hx => ?_
  rw [gateSignal.eq_of_mem hx.2]
  exact hx.1

end InfinitaryCombinatorics.PCF

/-!
# The exact high reading forces recovery of the original law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem gateSignal.recover (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    (hB : JechSystem a B) (hu : ∀ x, (V x).IsUltrafilterDual)
    (hU : U.IsUltrafilterDual) (hi : a i < τ)
    (ht : HasTrueCofinality
      (frame a (U.fubini fun y => gateSignal V Z i (e y))) (length τ)) :
    U.Eventually (fun y => e y ∈ Z) ∧
      HasTrueCofinality (frame a (U.fubini fun y => V (e y))) (length τ) := by
  have hW := hU.fubini (fun y => gateSignal V Z i (e y))
    (fun y => gateSignal.ultra hu Z i (e y))
  have hneg := ((hB.readout_iff hr hp hp hW.1 id).mp ht).2 _ hi
  have hpos := ((hB.readout_iff hr hp hp (Ideal.excludePoint_isProper i) id).mp
    (principal_tcf a hr i)).1
  have hz : U.Eventually fun y => e y ∈ Z := by
    change U.Eventually fun y => (gateSignal V Z i (e y)).Eventually
      (fun t => t ∉ B (a i)) at hneg
    refine U.eventually_mono hneg fun y hy => ?_
    by_contra hn
    rw [gateSignal.eq_of_not_mem hn] at hy
    exact (not_not.mp hy) (not_not.mp hpos)
  refine ⟨hz,?_⟩
  have he : (U.fubini fun y => gateSignal V Z i (e y)) =
      (U.fubini fun y => V (e y)) := by
    rw [← gateSignal.restrict_sum (Z := e ⁻¹' Z) U (fun y => V (e y)) i hz]
    rfl
  exact he ▸ ht

end InfinitaryCombinatorics.PCF

/-!
# Saturating a full-width collection of positive tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem JointPositive.compress (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (ha : #A ≤ κ)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, κ < a t) (hB : JechSystem a B)
    (hD : D.IsUltrafilterDual) (hu : ∀ j x, (F j x).IsUltrafilterDual)
    (hg : ∀ j x, (F j x).Eventually (· ∈ (B (b j))))
    (ht : ∀ j, HasTrueCofinality (frame a (D.fubini (F j))) (length (b j))) :
    ∃ (Y : Type u) (e : Y → X) (U : Ideal Y),
      #Y ≤ κ ∧ U.IsUltrafilterDual ∧
      ∀ j, HasTrueCofinality (frame a (U.fubini fun y => F j (e y))) (length (b j)) := by
  let L := {S : Set X // D.Eventually (· ∈ S)}
  let l₀ : L := ⟨Set.univ,D.eventually_of_forall fun _ => trivial⟩
  letI : Nonempty L := ⟨l₀⟩
  have hn (l : L) : l.val.Nonempty := by
    by_contra he
    exact hD.1.not_eventually_of_forall_not (fun x hx => he ⟨x,hx⟩) l.property
  have hd (l m : L) : ∃ r : L, r.val ⊆ l.val ∩ m.val :=
    ⟨⟨l.val ∩ m.val,D.eventually_and l.property m.property⟩,Subset.rfl⟩
  have hprog (t) := ha.trans_lt (hp t)
  have hl (j) (ν) (hv : ν < b j) : ∃ l : L, ∀ x ∈ l.val, (F j x).Small (· ∈ (B ν)) := by
    have hh := ((hB.readout_iff hr hprog hprog (hD.fubini (F j) (hu j)).1 id).mp (ht j)).2 _ hv
    refine ⟨⟨{x | (F j x).Small (· ∈ (B ν))},?_⟩,fun _ h' => h'⟩
    change D.Eventually fun x => (F j x).Eventually (fun t => t ∉ B ν) at hh
    exact D.eventually_mono hh fun x hx => (F j x).subset_small hx fun _ hi hn => hn hi
  obtain ⟨Y,e,U,hY,hU,_,h⟩ := sized_joint_localization (S := fun l : L => l.val)
    (T := fun _ : J => univ) hn hd hk hj (fun _ => (mk_set_le _).trans ha) hr hp hprog hB
    hu (fun j x => (F j x).eventually_of_forall fun _ => trivial) hg hl l₀
  exact ⟨Y,e,U,hY,hU,h⟩

end InfinitaryCombinatorics.PCF

/-!
# Full-width localization of unrestricted readings plus prescribed large sets
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

/-- The large sets are arbitrary additional demands on the same indices.
The low marker need only exist in the relevant positive generator. -/
theorem joint_signal_lift (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (ha : #A ≤ κ)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, κ < a t) (hB : JechSystem a B)
    (hD : D.IsUltrafilterDual) (hu : ∀ j x, (F j x).IsUltrafilterDual)
    (hm : ∀ j, ∃ i ∈ B (b j), a i < b j) (hR : ∀ j, D.Eventually (· ∈ (R j)))
    (ht : ∀ j, HasTrueCofinality (frame a (D.fubini (F j))) (length (b j))) :
    ∃ (Y : Type u) (e : Y → X) (U : Ideal Y),
      #Y ≤ κ ∧ U.IsUltrafilterDual ∧
      ∀ j, U.Eventually (fun y => e y ∈ R j) ∧
        HasTrueCofinality (frame a (U.fubini fun y => F j (e y))) (length (b j)) := by
  choose i hi hl using hm
  let Z (j) := {x ∈ R j | (F j x).Eventually (· ∈ (B (b j)))}
  let W (j) := gateSignal (F j) (Z j) (i j)
  have hprog (t) := ha.trans_lt (hp t)
  have hv (j) : D.Eventually (· ∈ (Z j)) := D.eventually_and (hR j)
    (((hB.readout_iff hr hprog hprog (hD.fubini (F j) (hu j)).1 id).mp (ht j)).1)
  have hw (j) : HasTrueCofinality (frame a (D.fubini (W j))) (length (b j)) := by
    rw [show D.fubini (W j) = D.fubini (F j) from gateSignal.restrict_sum _ _ _ (hv j)]
    exact ht j
  obtain ⟨Y,e,U,hY,hU,h⟩ := JointPositive.compress (F := W) hk hj ha hr hp hB hD
    (fun j => gateSignal.ultra (hu j) _ _)
    (fun j => gateSignal.positive (Z := Z j) (V := F j) (hi j) (fun _ hx => hx.2)) hw
  refine ⟨Y,e,U,hY,hU,fun j => ?_⟩
  obtain ⟨hz,hh⟩ := gateSignal.recover (e := e) (Z := Z j) hr hprog hB (hu j) hU (hl j) (h j)
  exact ⟨U.eventually_mono hz fun _ hy => hy.1,hh⟩

end InfinitaryCombinatorics.PCF

/-!
# Low-coordinate markers at a true sum reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X I J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {V : X → Ideal I} {p : J → I → A}
  {R : J → Set X} {b : J → Cardinal.{u}}

theorem JechSystem.marker (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t)
    {K : Ideal I} (hi : ∀ t, #I < a t) (hK : K.IsProper) {r : I → A}
    (ht : HasTrueCofinality (frame (a ∘ r) K) (length τ))
    (hl : ∀ j, a (r j) < τ) : ∃ i ∈ B τ, a i < τ := by
  have hs := ((h.readout_iff hr hp hi hK r).mp ht).1
  by_contra hn
  exact hK.not_eventually_of_forall_not
    (fun j hj => hn ⟨r j,hj,hl j⟩) hs

theorem readout_sum (hr : ∀ t, (a t).IsRegular) (hi : ∀ t, #I < a t)
    (hD : D.IsUltrafilterDual) (hu : ∀ x, (V x).IsUltrafilterDual) (r : I → A) :
    HasTrueCofinality (frame a (D.fubini fun x => (V x).pushforward r)) (length τ) ↔
      HasTrueCofinality (frame (a ∘ r) (D.fubini V)) (length τ) :=
  readout_tcf_iff r hr hi (hD.fubini V hu) τ

end InfinitaryCombinatorics.PCF

/-!
# One small sum for every requested product and every marked event
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X I J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {V : X → Ideal I} {p : J → I → A}
  {R : J → Set X} {b : J → Cardinal.{u}}

theorem joint_law_sample (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (ha : #A ≤ κ)
    (hi : #I ≤ κ) (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, κ < a t)
    (hB : JechSystem a B) (hD : D.IsUltrafilterDual)
    (hu : ∀ x, (V x).IsUltrafilterDual) (hR : ∀ j, D.Eventually (· ∈ (R j)))
    (ht : ∀ j, HasTrueCofinality (frame (a ∘ p j) (D.fubini V)) (length (b j)))
    (hl : ∀ j i, a (p j i) < b j) :
    ∃ (Y : Type u) (e : Y → X) (U : Ideal Y),
      #Y ≤ κ ∧ U.IsUltrafilterDual ∧
      ∀ j, U.Eventually (fun y => e y ∈ R j) ∧
        HasTrueCofinality (frame (a ∘ p j) (U.fubini fun y => V (e y))) (length (b j)) := by
  let F (j : J) (x : X) := (V x).pushforward (p j)
  have hv (t) := hi.trans_lt (hp t)
  have hm (j) := hB.marker hr (fun t => ha.trans_lt (hp t)) hv (hD.fubini V hu).1 (ht j) (hl j)
  obtain ⟨Y,e,U,hY,hU,hs⟩ := joint_signal_lift (F := F) hk hj ha hr hp hB hD
    (fun j x => (hu x).pushforward _) hm hR
    (fun j => (readout_sum hr hv hD hu (p j)).mpr (ht j))
  exact ⟨Y,e,U,hY,hU,fun j => ⟨(hs j).1,
    (readout_sum (V := fun y => V (e y)) hr hv hU (fun y => hu (e y)) (p j)).mp (hs j).2⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# Real sections through an arbitrary positive event over a fixed marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Z Y A I J : Type u} {D : Ideal X} {L : Ideal Z}
  {π : X → Z} {U : Ideal Y} {V : X → Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {p : J → I → A} {R : J → Set X} {b : J → Cardinal.{u}}

abbrev LawSection (L : Ideal Z) (π : X → Z) :=
  {f : Z → X // L.Eventually (fun z => π (f z) = z)}

theorem LawSection.hit (hD : D.IsUltrafilterDual) (π : X → Z) {S : X → Prop}
    (hs : D.Eventually S) :
    ∃ f : LawSection (D.pushforward π) π, (D.pushforward π).Eventually (fun z => S (f.val z)) := by
  classical
  have hx : ∃ x, S x := by
    by_contra! hn
    exact hD.1.not_eventually_of_forall_not hn hs
  let P (z : Z) := ∃ x, π x = z ∧ S x
  let f (z : Z) := if h : P z then h.choose else hx.choose
  have ht : (D.pushforward π).Eventually P :=
    D.eventually_mono hs fun x h => ⟨x,rfl,h⟩
  have hm (z) (h : P z) : π (f z) = z ∧ S (f z) := by
    rw [show f z = h.choose from dif_pos h]
    exact h.choose_spec
  exact ⟨⟨f, (D.pushforward π).eventually_mono ht fun z h => (hm z h).1⟩,
    (D.pushforward π).eventually_mono ht fun z h => (hm z h).2⟩

end InfinitaryCombinatorics.PCF

/-!
# Express a large law by small sections with identical first marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Z Y A I J : Type u} {D : Ideal X} {L : Ideal Z}
  {π : X → Z} {U : Ideal Y} {V : X → Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {p : J → I → A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem LawSection.lift (hD : D.IsUltrafilterDual) (π : X → Z) :
    ∃ K : Ideal (LawSection (D.pushforward π) π), K.IsUltrafilterDual ∧
      (K.fubini fun f => (D.pushforward π).pushforward f.val) = D := by
  let M := D.pushforward π
  let F (f : LawSection M π) := M.pushforward f.val
  have hu (f : LawSection M π) := (hD.pushforward π).pushforward f.val
  have hl : ((Ideal.emptyOnly _).fubini F).Le D := by
    intro S hS
    refine (hD.small_iff_not_eventually _).mpr ?_
    intro hs
    obtain ⟨f,hf⟩ := LawSection.hit hD π hs
    have ht : (F f).Small S := not_not.mp (hS f)
    exact ((hu f).small_iff_not_eventually S).mp ht hf
  obtain ⟨K,hK,_,hk⟩ := sumDemand.lift hu hD hl
  exact ⟨K,hK,hk⟩

end InfinitaryCombinatorics.PCF

/-!
# Every small sum of sections preserves the entire marginal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Z Y A I J : Type u} {D : Ideal X} {L : Ideal Z}
  {π : X → Z} {U : Ideal Y} {V : X → Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {p : J → I → A} {R : J → Set X} {b : J → Cardinal.{u}}

def sectionProduct (U : Ideal Y) (L : Ideal Z) : Ideal (Y × Z) :=
  U.fubini fun y => L.pushforward (Prod.mk y)

def sectionEval (f : Y → LawSection L π) (t : Y × Z) := (f t.1).val t.2

theorem sectionProduct.ultra (hU : U.IsUltrafilterDual) (hL : L.IsUltrafilterDual) :
    (sectionProduct U L).IsUltrafilterDual :=
  hU.fubini _ fun _ => hL.pushforward _

theorem sectionProduct.exact (hU : U.IsUltrafilterDual) (f : Y → LawSection L π) :
    (sectionProduct U L).pushforward (π ∘ sectionEval f) = L := by
  refine Ideal.ext fun S => ?_
  change (U.Eventually (fun y => L.Small (fun z => S (π ((f y).val z))))) ↔ L.Small S
  constructor
  · intro hh
    by_contra hn
    apply hU.1.not_eventually_of_forall_not _ hh
    intro y hy
    exact hn (L.subset_small (L.union_small hy (f y).property) fun z hz =>
      or_iff_not_imp_right.mpr fun he => (not_not.mp he).symm ▸ hz)
  intro hh
  refine U.eventually_of_forall fun y => L.subset_small (L.union_small hh (f y).property) ?_
  intro z hz
  exact or_iff_not_imp_right.mpr fun he => not_not.mp he ▸ hz

end InfinitaryCombinatorics.PCF

/-!
# One small law retains a full marginal together with all scheduled readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Z Y A I J : Type u} {D : Ideal X} {L : Ideal Z}
  {π : X → Z} {U : Ideal Y} {V : X → Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {p : J → I → A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem joint_law_marginal (π : X → Z) (hz : #Z ≤ κ) (hk : ℵ₀ ≤ κ)
    (hj : #J ≤ κ) (ha : #A ≤ κ) (hi : #I ≤ κ)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, κ < a t)
    (hB : JechSystem a B) (hD : D.IsUltrafilterDual)
    (hu : ∀ x, (V x).IsUltrafilterDual) (hR : ∀ j, D.Eventually (· ∈ (R j)))
    (ht : ∀ j, HasTrueCofinality (frame (a ∘ p j) (D.fubini V)) (length (b j)))
    (hl : ∀ j i, a (p j i) < b j) :
    ∃ (Y : Type u) (e : Y → X) (U : Ideal Y),
      #Y ≤ κ ∧ U.IsUltrafilterDual ∧ U.pushforward (π ∘ e) = D.pushforward π ∧
      ∀ j, U.Eventually (fun y => e y ∈ R j) ∧
        HasTrueCofinality (frame (a ∘ p j) (U.fubini fun y => V (e y))) (length (b j)) := by
  obtain ⟨K,hK,hc⟩ := LawSection.lift hD π
  let L := D.pushforward π
  let F (f : LawSection L π) := L.pushforward f.val
  let W (f : LawSection L π) := (F f).fubini V
  let M (j : J) := {f : LawSection L π | (F f).Eventually (· ∈ (R j))}
  have hm (j) : K.Eventually (· ∈ (M j)) :=
    (Ideal.fubini_eventually_iff K F _).mp (show (K.fubini F).Eventually (· ∈ (R j)) from hc.symm ▸ hR j)
  have hw (f : LawSection L π) := ((hD.pushforward π).pushforward f.val).fubini V hu
  have hx : K.fubini W = D.fubini V := congrArg (fun T : Ideal X => T.fubini V) hc
  obtain ⟨Y,f,U,hY,hU,hy⟩ := joint_law_sample hk hj ha hi hr hp hB hK hw hm
    (p := p) (b := b) (by rw [hx]; exact ht) hl
  have hsize : #(Y × Z) ≤ κ := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' hY hz).trans_eq (mul_eq_self hk)
  refine ⟨Y × Z,sectionEval f,sectionProduct U L,hsize,
    sectionProduct.ultra hU (hD.pushforward π),sectionProduct.exact hU f,?_⟩
  intro j
  exact ⟨(Ideal.fubini_eventually_iff U (fun y => L.pushforward (Prod.mk y)) _).mpr
    (hy j).1,(hy j).2⟩

end InfinitaryCombinatorics.PCF

/-!
# Arbitrary original-coordinate schedules on a prescribed club law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

noncomputable section

def scheduledEntry (k : Point δ → Cardinal.{u}) (r : Point δ → ℕ) (j : Point δ) :=
  rowArray k (j,r j)

end

theorem CutRowData.scheduled (h : CutRowData k μ G C) (r : Point δ → ℕ) :
    ClubReading (scheduledEntry k r) :=
  ⟨fun j => rowArray_regular h.aleph (j,r j),
    fun j => (h.size j).trans (base_lt_horizontalRow k (r j) j)⟩

end InfinitaryCombinatorics.PCF

/-!
# A moving-row read at the top strictly dominates every real coordinate
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem CutRowData.scheduled_above (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hv : V.IsUltrafilterDual) (hs : ((pointNS hd h.uncountable).localize (· ∈ E)).Le V)
    (ht : HasTrueCofinality (frame (scheduledEntry k r) V) (length τ)) : μ < τ := by
  let hb := h.scheduled r
  have hr := true_length_regular hb.regular hv.1 ht
  refine lt_of_le_of_ne (le_of_not_gt ?_) fun hh => h.singular.not_isRegular (hh.symm ▸ hr)
  intro hlt
  obtain ⟨j,hj⟩ := he _ hlt
  have hh : V.Eventually (· ∈ (Ici j : Set _)) := by
    exact hs _ ⟨_,PcfProject.isClub_Ici j,fun _ hx hn => hn.1 hx⟩
  have ho : OnSupport (scheduledEntry k r) (Ici j) τ :=
    ⟨V,hv,fun hn => (hv.small_iff_not_eventually _).mp hn hh,ht⟩
  obtain ⟨l,hl,hle⟩ := ho.lower hb.regular
  exact hle.not_gt ((hj.trans_le (h.strict.monotone hl)).trans
    (base_lt_horizontalRow k (r l) l))

end InfinitaryCombinatorics.PCF

/-!
# Localize one chosen source simultaneously for all moving slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem ClubReservoir.sample (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize (· ∈ E)).Le V)
    (hK : K.IsUltrafilterDual) (hc : K.fubini CutFiber.law = V)
    {R : J → Set (CutFiber P)} (hj : #J ≤ δ) (hR : ∀ j, K.Eventually (· ∈ (R j)))
    (ht : ∀ j, HasTrueCofinality (frame (scheduledEntry k (H j)) V) (length (ν j))) :
    ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y),
      #Y ≤ δ ∧ D.IsUltrafilterDual ∧
      D.pushforward (CutFiber.site ∘ e) = K.pushforward CutFiber.site ∧
      ∀ j, D.Eventually (fun y => e y ∈ R j) ∧
        HasTrueCofinality (frame (scheduledEntry k (H j))
          (D.fubini fun y => (e y).law)) (length (ν j)) := by
  refine joint_law_marginal CutFiber.site (mk_ord_toType _).le (p := fun j i => (i,H j i)) (b := ν)
    h.uncountable.le hj h.pair_small (mk_ord_toType _).le
    (rowArray_regular h.aleph)
    (fun x => (h.large x.1).trans (base_lt_horizontalRow k x.2 x.1))
    h.system hK (fun x => (x.cut w.toClubPressure).ultra) hR ?_
    (fun j i => (q.small_entry h hd (i,H j i)).trans (h.scheduled_above hd he hv hs (ht j)))
  rw [hc]
  exact ht

end InfinitaryCombinatorics.PCF

/-!
# One family of genuine local labels for the entire requested list
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem CutRowData.sample_labels (h : CutRowData k μ G C)
    (w : ClubPressure E P) (hY : #Y ≤ δ) (hD : D.IsUltrafilterDual)
    (ht : ∀ j, HasTrueCofinality (frame (scheduledEntry k (H j))
      (D.fubini fun y => (e y).law)) (length (ν j))) :
    ∃ z : J → Y → Cardinal.{u},
      ∀ j, (∀ y, HasTrueCofinality (frame (scheduledEntry k (H j))
        (e y).law) (length (z j y))) ∧
        HasTrueCofinality (frame (z j) D) (length (ν j)) := by
  have hw (y : Y) := ((e y).cut w).ultra
  have hz (j : J) (y : Y) := (h.scheduled (H j)).realize (hw y)
  choose z _ hu using hz
  refine ⟨z,fun j => ⟨hu j,?_⟩⟩
  exact labels_of_fubini_value (h.scheduled (H j)).regular
    (fun i => hY.trans_lt ((h.large i).trans (base_lt_horizontalRow k (H j i) i)))
    hw (hu j) hD (ht j)

end InfinitaryCombinatorics.PCF

/-!
# Two exact simultaneous readings at a fixed source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

structure CoupledRead (k : Point δ → Cardinal.{u}) (V : Ideal (Point δ)) (D : Ideal Y)
    (e : Y → CutFiber P) (r : Point δ → ℕ) (z : Y → Cardinal.{u}) : Prop where
  inner : ∀ y, HasTrueCofinality (frame (scheduledEntry k r) (e y).law) (length (z y))
  score : ∀ τ : Cardinal.{u}, HasTrueCofinality (frame z D) (length τ) ↔
    HasTrueCofinality (frame (scheduledEntry k r) V) (length τ)
  source : ∀ τ : Cardinal.{u}, HasTrueCofinality (frame (scheduledEntry k r)
    (D.fubini fun y => (e y).law)) (length τ) ↔
    HasTrueCofinality (frame (scheduledEntry k r) V) (length τ)

theorem ClubReservoir.coupled (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize (· ∈ E)).Le V)
    (hK : K.IsUltrafilterDual) (hc : K.fubini CutFiber.law = V)
    (H : J → Point δ → ℕ) {R : J → Set (CutFiber P)} (hj : #J ≤ δ)
    (hR : ∀ j, K.Eventually (· ∈ (R j))) :
    ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y) (z : J → Y → Cardinal.{u}),
      #Y ≤ δ ∧ D.IsUltrafilterDual ∧
      D.pushforward (CutFiber.site ∘ e) = K.pushforward CutFiber.site ∧
      ∀ j, D.Eventually (fun y => e y ∈ R j) ∧ CoupledRead k V D e (H j) (z j) := by
  choose b _ ht using fun j => (h.scheduled (H j)).realize hv
  obtain ⟨Y,e,D,hY,hD,hπ,hg⟩ := w.sample h hd q he hv hs hK hc hj hR ht
  obtain ⟨z,hz⟩ := h.sample_labels w.toClubPressure hY hD fun j => (hg j).2
  refine ⟨Y,e,D,z,hY,hD,hπ,fun j => ⟨(hg j).1,(hz j).1,?_,?_⟩⟩
  · intro τ
    exact ⟨fun u => unique_tcf _ (hz j).2 u ▸ ht j,
      fun u => unique_tcf _ (ht j) u ▸ (hz j).2⟩
  · intro τ
    exact ⟨fun u => unique_tcf _ (hg j).2 u ▸ ht j,
      fun u => unique_tcf _ (ht j) u ▸ (hg j).2⟩

end InfinitaryCombinatorics.PCF

/-!
# Marked source events and owner clubs on one small index
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem ClubReservoir.region (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize (· ∈ E)).Le V)
    (hK : K.IsUltrafilterDual) (hl : (cutFiberIdeal P hd h.uncountable).Le K)
    (hc : K.fubini CutFiber.law = V)
    (H : J → Point δ → ℕ) (hj : #J ≤ δ)
    {F B : J → Set (Point δ)} (hF : ∀ j, IsClub (F j)) (hB : ∀ j, V.Eventually (· ∈ (B j))) :
    ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y) (z : J → Y → Cardinal.{u}),
      #Y ≤ δ ∧ D.IsUltrafilterDual ∧
      D.pushforward (CutFiber.site ∘ e) = K.pushforward CutFiber.site ∧
      ∀ j, D.Eventually (fun y => e y ∈ fiberRegion P (F j) ∧ (e y).law.Eventually (· ∈ (B j))) ∧
        CoupledRead k V D e (H j) (z j) := by
  let R (j : J) := {x : CutFiber P | x ∈ fiberRegion P (F j) ∧ x.law.Eventually (· ∈ (B j))}
  refine w.coupled (R := R) h hd q he hv hs hK hc H hj ?_
  intro j
  have hm : K.Eventually (· ∈ (fiberRegion P (F j))) := hl _ ⟨_,hF j,fun _ hx hn => hn hx⟩
  have hb : (K.fubini CutFiber.law).Eventually (· ∈ (B j)) := hc.symm ▸ hB j
  exact K.eventually_and hm ((Ideal.fubini_eventually_iff K CutFiber.law _).mp hb)

end InfinitaryCombinatorics.PCF

/-!
# One common small lift, including all original rows and every owner tail
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

structure ScheduledLift (k : Point δ → Cardinal.{u}) (V : Ideal (Point δ))
    (H : J → Point δ → ℕ) (F B : J → Set (Point δ))
    (e : Y → CutFiber P) (D : Ideal Y) (z : J → Y → Cardinal.{u})
    (s : ℕ → Y → Cardinal.{u}) : Prop where
  small : #Y ≤ δ
  ultra : D.IsUltrafilterDual
  tail : ∀ i, D.Eventually (fun y => e y ∈ fiberRegion P (Ici i))
  marked : ∀ j, D.Eventually (fun y => e y ∈ fiberRegion P (F j) ∧ (e y).law.Eventually (· ∈ (B j)))
  scheduled : ∀ j, CoupledRead k V D e (H j) (z j)
  fixed : ∀ m, CoupledRead k V D e (fun _ => m) (s m)

theorem CutRowData.row_codes (h : CutRowData k μ G C) :
    ∃ c : ℕ → Point δ, ∃ g : Point δ → ℕ, ∀ n, g (c n) = n := by
  have hh : #(ULift.{u} ℕ) ≤ #(Point δ) := by
    simp only [mk_uLift,mk_nat,lift_aleph0,Point,mk_ord_toType]
    exact h.uncountable.le
  obtain ⟨f⟩ := (show Nonempty (ULift.{u} ℕ ↪ Point δ) from hh)
  let c (n : ℕ) := f (ULift.up n)
  have hi : Function.Injective c := fun _ _ h' => congrArg ULift.down (f.injective h')
  exact ⟨c,Function.invFun c,Function.leftInverse_invFun hi⟩

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous compression for club, tail and arbitrary row tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem ClubReservoir.schedules_over (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (q : TracePlateau k μ G E d)
    (he : ∀ ξ < μ, ∃ i, ξ < k i) (hv : V.IsUltrafilterDual)
    (hs : ((pointNS hd h.uncountable).localize (· ∈ E)).Le V)
    (hK : K.IsUltrafilterDual) (hl' : (cutFiberIdeal P hd h.uncountable).Le K)
    (hc : K.fubini CutFiber.law = V)
    (H : J → Point δ → ℕ) (hj : #J ≤ δ)
    {F B : J → Set (Point δ)} (hF : ∀ j, IsClub (F j)) (hB : ∀ j, V.Eventually (· ∈ (B j))) :
    ∃ (Y : Type u) (e : Y → CutFiber P) (D : Ideal Y)
      (z : J → Y → Cardinal.{u}) (s : ℕ → Y → Cardinal.{u}),
      D.pushforward (CutFiber.site ∘ e) = K.pushforward CutFiber.site ∧
      ScheduledLift k V H F B e D z s := by
  obtain ⟨c,g,hg⟩ := h.row_codes
  let R : J ⊕ Point δ → Point δ → ℕ := Sum.elim H (fun i _ => g i)
  let A : J ⊕ Point δ → Set (Point δ) := Sum.elim F Ici
  let L : J ⊕ Point δ → Set (Point δ) := Sum.elim B (fun _ => univ)
  have hr : #(J ⊕ Point δ) ≤ δ := by
    rw [mk_sum,lift_id,lift_id,mk_ord_toType]
    exact (add_le_add hj (le_refl δ)).trans_eq (add_eq_self h.uncountable.le)
  have ha : ∀ j, IsClub (A j) := by
    rintro (j|i)
    · exact hF j
    exact PcfProject.isClub_Ici i
  have hl : ∀ j, V.Eventually (· ∈ (L j)) := by
    rintro (j|i)
    · exact hB j
    exact V.eventually_of_forall fun _ => trivial
  obtain ⟨Y,e,D,t,hY,hD,hπ,ht⟩ := w.region h hd q he hv hs hK hl' hc R hr ha hl
  refine ⟨Y,e,D,t ∘ Sum.inl,fun n => t (.inr (c n)),hπ,hY,hD,
    fun i => D.eventually_mono (ht (.inr i)).1 (fun _ hx => hx.1),
    fun j => (ht (.inl j)).1,fun j => (ht (.inl j)).2,?_⟩
  intro m
  have hm : R (.inr (c m)) = (fun _ => m) := funext fun _ => hg m
  exact hm ▸ (ht (.inr (c m))).2

end InfinitaryCombinatorics.PCF
