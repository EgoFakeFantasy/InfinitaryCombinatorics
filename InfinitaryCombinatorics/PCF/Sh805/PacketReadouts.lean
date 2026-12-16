import InfinitaryCombinatorics.PCF.Sh805.StrictGraphClub

/-!
# Stability of the label of a sum

The outer law is not required to be uniform, or even small. All
coordinates here live in one fixed progressive product. We use both
directions of the generator test, not monotonicity of tcf in factors.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A X : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {D : Ideal X} {V : X → Ideal A} {τ : Cardinal.{u}}

/-- Eventually constant inner labels are preserved by every sum. -/
theorem JechSystem.tcf_sum_of_eventually (hB : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hd : D.IsUltrafilterDual) (hv : ∀ x, (V x).IsUltrafilterDual)
    (hc : D.Eventually fun x => HasTrueCofinality (frame a (V x)) (length τ)) :
    HasTrueCofinality (frame a (D.fubini V)) (length τ) := by
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr (hd.fubini V hv)
  have h₁ : ν ≤ τ :=
    hB.tcf_le_of_mem (hd.fubini V hv) ht (D.eventually_mono hc fun x hx =>
      ((hv x).small_or_compl_small _).resolve_left
        (ultra_generator hr hp (hB.generates _) (hv x) hx))
  have h₂ : τ ≤ ν := by
    have hν : D.Eventually fun x => (V x).Eventually (· ∈ (B ν)) :=
      ((hd.fubini V hv).small_or_compl_small _).resolve_left
        (ultra_generator hr hp (hB.generates _) (hd.fubini V hv) ht)
    by_contra hn
    exact hd.1.not_eventually_false (D.eventually_mono (D.eventually_and hc hν)
      fun x hx => hn (hB.tcf_le_of_mem (hv x) hx.1 hx.2))
  exact le_antisymm h₁ h₂ ▸ ht

end InfinitaryCombinatorics.PCF

/-!
# Localize several labels at one small outer law

For a finite family of representations of generator limits the *same*
small Fubini sum suffices for all the coordinates. At the induction
step run scalar localization on the small sums already constructed
over each refinement of the test tail. No bound on the number of tests
or on the set of available approximants is imposed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A X L J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {F : Finset J} {S : L → Set X} {V : J → X → Ideal A}
  {T : J → Set A} {τ : J → Cardinal.{u}}

/-- A single choice of at most κ witnesses on an arbitrary initial tail. -/
theorem finite_joint_localization [Nonempty L]
    (hne : ∀ l, (S l).Nonempty) (hd : ∀ l m, ∃ n, S n ⊆ S l ∩ S m)
    (hk : ℵ₀ ≤ κ) (hT : ∀ j ∈ F, #(T j) ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hprog : ∀ i, #A < a i) (hB : JechSystem a B)
    (hu : ∀ j ∈ F, ∀ x, (V j x).IsUltrafilterDual)
    (hc : ∀ j ∈ F, ∀ x, (V j x).Eventually (· ∈ (T j)))
    (he : ∀ j ∈ F, ∀ x, (V j x).Eventually (· ∈ (B (τ j))))
    (hl : ∀ j ∈ F, ∀ ν < τ j, ∃ l, ∀ x ∈ S l, (V j x).Small (· ∈ (B ν))) :
    ∀ l : L, ∃ (Y : Type u) (f : Y → X) (D : Ideal Y),
      #Y ≤ κ ∧ D.IsUltrafilterDual ∧ (∀ y, f y ∈ S l) ∧
      ∀ j ∈ F, HasTrueCofinality (frame a (D.fubini fun y => V j (f y))) (length (τ j)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro l
    obtain ⟨x,hx⟩ := hne l
    exact ⟨PUnit.{u+1},fun _ => x,Ideal.excludePoint PUnit.unit,
      mk_punit.trans_le (one_le_aleph0.trans hk),
      Ideal.excludePoint_isUltrafilterDual _,fun _ => hx,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert j F _ ih =>
    have hsub := Finset.subset_insert j F
    have hj := Finset.mem_insert_self j F
    choose Y f D hY hD hf ht using ih (fun i hi => hT i (hsub hi))
      (fun i hi => hu i (hsub hi)) (fun i hi => hc i (hsub hi))
      (fun i hi => he i (hsub hi)) (fun i hi => hl i (hsub hi))
    let W (m : L) := (D m).fubini fun y => V j (f m y)
    have hw (m : L) : (W m).IsUltrafilterDual :=
      (hD m).fubini _ (fun _ => hu j hj _)
    choose b _ hb using fun m => ultra_tcf_indexed hr (hw m)
    let R (l : L) := {m | S m ⊆ S l}
    have hrn (l) : (R l).Nonempty := ⟨l,Subset.rfl⟩
    have hrd (l m) : ∃ n, R n ⊆ R l ∩ R m := by
      obtain ⟨n,hn⟩ := hd l m
      exact ⟨n, fun r h => ⟨(show S r ⊆ S n from h).trans (hn.trans inter_subset_left),
        (show S r ⊆ S n from h).trans (hn.trans inter_subset_right)⟩⟩
    have hlt (ν) (hv : ν < τ j) : ∃ l, ∀ m ∈ R l, (W m).Small (· ∈ (B ν)) := by
      obtain ⟨l,hl'⟩ := hl j hj ν hv
      exact ⟨l,fun m hm => (D m).eventually_of_forall fun y => hl' _ (hm (hf m y))⟩
    intro l
    have ho := smallOn_of_generator_limit R hrn hrd hk (hT j hj) hr hp hprog hB hw hb
      (fun m => (D m).eventually_of_forall fun y => hc j hj (f m y))
      (fun m => (D m).eventually_of_forall fun y => he j hj (f m y)) hlt l
    obtain ⟨M,hm,hM,E,hE,_,hfinal⟩ := ho.fubini hr hp hw hb
    let Z := Σ m : M, Y m.val
    let g (z : Z) := f z.1.val z.2
    let P (m : M) : Ideal Z := (D m.val).pushforward (fun y => ⟨m,y⟩)
    have hz : #Z ≤ κ := by
      dsimp [Z]
      rw [mk_sigma]
      exact (sum_le_sum _ (fun _ : M => κ) (fun m => hY m.val)).trans
        ((sum_const' _ _).trans_le ((mul_le_mul' hM le_rfl).trans_eq (mul_eq_self hk)))
    refine ⟨Z,g,E.fubini P,hz,hE.fubini _ (fun m => (hD m.val).pushforward _),
      fun z => hm z.1.property (hf _ _),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hfinal
    exact hB.tcf_sum_of_eventually hr hprog hE
      (V := fun m : M => (D m.val).fubini fun y => V i (f m.val y))
      (fun m => (hD m.val).fubini _ (fun _ => hu i (hsub hi) _))
      (E.eventually_of_forall fun m => ht m.val i hi)

end InfinitaryCombinatorics.PCF

/-!
# Reading full stable traces with uniform ultrafilters

Stability is a condition on all full-sized thinnings. It suffices for
the *same* uniform ultrafilter to read the stable label of every map
in a finite packet, even when the images have different sizes.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J A : Type u} {κ τ : Cardinal.{u}} {W : Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : I → A}
  {T : Set I}

theorem full_size_ultra (hk : ℵ₀ ≤ κ) (ht : κ ≤ #T) :
    ∃ U : Ideal I, U.IsUltrafilterDual ∧ U.Eventually (· ∈ T) ∧
      ∀ S : Set I, U.Eventually (· ∈ S) → κ ≤ #S := by
  classical
  have hp := aleph0_pos.trans_le hk
  let J : Ideal I := {
    Small := fun P => #{i ∈ T | P i} < κ
    empty_small := by simpa using hp
    subset_small := fun {P Q} h he =>
      (mk_le_mk_of_subset (show {i ∈ T | Q i} ⊆ {i ∈ T | P i} from
        fun i h' => ⟨h'.1,he i h'.2⟩)).trans_lt h
    union_small := by
      intro P Q hP hQ
      have hs : {i ∈ T | P i ∨ Q i} ⊆ {i ∈ T | P i} ∪ {i ∈ T | Q i} := by
        rintro i ⟨hi,h|h⟩
        · exact Or.inl ⟨hi,h⟩
        · exact Or.inr ⟨hi,h⟩
      exact (mk_le_mk_of_subset hs).trans_lt
        ((mk_union_le _ _).trans_lt (add_lt_of_lt hk hP hQ)) }
  have hj : J.IsProper := by
    change ¬ #{i ∈ T | True} < κ
    simpa using ht.not_gt
  obtain ⟨U,hU,he⟩ := exists_ultrafilterDual_ideal_extending J hj
  refine ⟨U,hU,he _ ?_,fun S hS => le_of_not_gt fun h => ?_⟩
  · change #{i ∈ T | i ∉ T} < κ
    simpa using hp
  exact hU.not_small_and_compl_small _ ⟨he (· ∈ S) ((mk_le_mk_of_subset
    (show {i ∈ T | i ∈ S} ⊆ S from fun _ hi => hi.2)).trans_lt h),hS⟩

theorem FullStableTrace.read_uniform (h : FullStableTrace a d κ T τ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i) (hB : JechSystem a B)
    (hw : W.IsUltrafilterDual) (he : W.Eventually (· ∈ T))
    (hm : ∀ S : Set I, W.Eventually (· ∈ S) → κ ≤ #S) :
    HasTrueCofinality (frame a (W.pushforward d)) (length τ) := by
  have hu := hw.pushforward d
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hu
  have hn : W.Eventually (· ∈ (d ⁻¹' B ν)) := (hu.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (hB.generates _) hu ht)
  have hlo : τ ≤ ν := by
    have ha := h.2 (T ∩ d ⁻¹' B ν) inter_subset_left (hm _ (W.eventually_and he hn))
    have hs : d '' (T ∩ d ⁻¹' B ν) ⊆ B ν := by
      rintro _ ⟨i,hi,rfl⟩
      exact hi.2
    exact Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp (hB.generates ν).small _
      (ha.mono hs))
  have hup : ν ≤ τ := by
    apply hB.tcf_le_of_mem hu ht
    apply (hu.small_or_compl_small _).resolve_left
    intro hs
    have hq : W.Eventually fun i => d i ∉ B τ :=
      W.subset_small hs (fun _ hi => not_not.mp hi)
    obtain ⟨V,hV,hpos,hc⟩ := h.2 {i ∈ T | d i ∉ B τ} (fun _ hi => hi.1)
      (hm _ (W.eventually_and he hq))
    apply ultra_generator hr hp (hB.generates τ) hV hc
    apply V.subset_small ((hV.small_or_compl_small _).resolve_left hpos)
    rintro _ hb ⟨i,hi,rfl⟩
    exact hi.2 hb
  exact le_antisymm hup hlo ▸ ht

theorem finite_full_traces (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hk : 0 < κ) (ht : κ ≤ #T) (r : J → I → A) (F : Finset J) :
    ∃ S ⊆ T, κ ≤ #S ∧ ∀ j ∈ F, ∃ ν, FullStableTrace a (r j) κ S ν := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨T,Subset.rfl,ht,by simp⟩
  | @insert j F _ ih =>
    obtain ⟨S,hs,hkS,hS⟩ := ih
    obtain ⟨R,hR,ν,hν⟩ := full_stable_trace hr hp (r j) hk hkS
    refine ⟨R,hR.trans hs,hν.1,fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨ν,hν⟩
    obtain ⟨ρ,hρ⟩ := hS i hi
    exact ⟨ρ,hν.1,fun Z hz => hρ.2 Z (hz.trans hR)⟩

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous stable graph traces of a joint law

Project an ultrafilter on sites and heights through a finite list
of maps into a fixed progressive array. A common small system of
full-site stable graphs realizes every resulting label. The constraint
set can be any one prescribed large set of the original joint law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {T : Set I} {W : Ideal (I × ℕ)} {R : Set (I × ℕ)}
  {τ : J → Cardinal.{u}} {d : J → I × ℕ → A}

/-- For every finite sublist, localize all its labels on the same
small list of graphs. The maps `d` need not have disjoint ranges. -/
theorem joint_graph_traces (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hB : JechSystem a B) (hk : ℵ₀ ≤ #T) (ht : ∀ i, #T < a i)
    (hw : W.IsUltrafilterDual) (he : W.Eventually fun z => z.1 ∈ T)
    (hm : ∀ S : Set I, (W.pushforward Prod.fst).Eventually (· ∈ S) → #T ≤ #S)
    (hR : W.Eventually (· ∈ R)) (F : Finset J)
    (hc : ∀ j ∈ F, HasTrueCofinality (frame a (W.pushforward (d j))) (length (τ j))) :
    ∃ (Y : Type u) (P : Y → Set I) (w : Y → I → ℕ) (D : Ideal Y) (b : J → Y → Cardinal.{u}),
      #Y ≤ #T ∧ D.IsUltrafilterDual ∧ (∀ y, #T ≤ #(P y)) ∧
      (∀ y, ∀ i ∈ P y, (i,w y i) ∈ R) ∧ ∀ j ∈ F,
        (∀ y, FullStableTrace a (fun i => d j (i,w y i)) #T (P y) (b j y)) ∧
        HasTrueCofinality (frame (b j) D) (length (τ j)) := by
  classical
  let M := {z : I × ℕ | z.1 ∈ T ∧ z ∈ R ∧ ∀ j ∈ F, d j z ∈ B (τ j)}
  have hM : W.Eventually (· ∈ M) := by
    have hh (G : Finset J) (hs : G ⊆ F) :
        W.Eventually fun z => ∀ j ∈ G, d j z ∈ B (τ j) := by
      induction G using Finset.induction_on with
      | empty => exact W.eventually_of_forall (by simp)
      | @insert j G _ ih =>
        have hq : W.Eventually fun z => d j z ∈ B (τ j) :=
          ((hw.pushforward (d j)).small_or_compl_small _).resolve_left
            (ultra_generator hr hp (hB.generates _) (hw.pushforward _) (hc j (hs (by simp))))
        apply W.eventually_mono (W.eventually_and hq (ih ((Finset.subset_insert j G).trans hs)))
        intro z hz i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hz.1
        exact hz.2 _ hi
    exact W.eventually_and he (W.eventually_and hR (hh F (by exact fun _ h => h)))
  let X := {q : (I → ℕ) × Set I // #T ≤ #q.2 ∧
    (∀ i ∈ q.2, (i,q.1 i) ∈ M) ∧
    ∀ j ∈ F, ∃ ν, FullStableTrace a (fun i => d j (i,q.1 i)) #T q.2 ν}
  let L := {Z : Set (I × ℕ) // W.Eventually (· ∈ Z)}
  let l₀ : L := ⟨M,hM⟩
  letI : Nonempty L := ⟨l₀⟩
  let S (l : L) := {x : X | ∀ i ∈ x.val.2, (i,x.val.1 i) ∈ l.val}
  have hne (l : L) : (S l).Nonempty := by
    let P := {i | ∃ n, (i,n) ∈ M ∩ l.val}
    have hP : #T ≤ #P := hm _ (W.eventually_mono (W.eventually_and hM l.property)
      fun z hz => ⟨z.2,hz⟩)
    choose! g hg using (show ∀ i ∈ P, ∃ n, (i,n) ∈ M ∩ l.val from fun _ h => h)
    obtain ⟨Q,hQ,hkQ,h⟩ := finite_full_traces hr hp (aleph0_pos.trans_le hk)
      hP (fun j i => d j (i,g i)) F
    exact ⟨⟨(g,Q),hkQ,fun i hi => (hg i (hQ hi)).1,h⟩,fun i hi => (hg i (hQ hi)).2⟩
  have hd (l m : L) : ∃ k, S k ⊆ S l ∩ S m :=
    ⟨⟨l.val ∩ m.val, W.eventually_and l.property m.property⟩,
      fun _ h => ⟨fun _ hi => (h _ hi).1,fun _ hi => (h _ hi).2⟩⟩
  choose U hu htu hmu using fun x : X => full_size_ultra hk x.property.1
  let V (j : J) (x : X) := (U x).pushforward (fun i => d j (i,x.val.1 i))
  have hv (j : J) (x : X) : (V j x).IsUltrafilterDual := (hu x).pushforward _
  choose c hreg htc using fun j x => ultra_tcf_indexed hr (hv j x)
  have hstable (j) (hj : j ∈ F) (x : X) :
      FullStableTrace a (fun i => d j (i,x.val.1 i)) #T x.val.2 (c j x) := by
    obtain ⟨ν,hν⟩ := x.property.2.2 j hj
    have eq := unique_tcf _ (hν.read_uniform hr hp hB (hu x) (htu x) (hmu x)) (htc j x)
    exact eq ▸ hν
  let A' (j) := range (fun z : T × ℕ => d j (z.1.val,z.2))
  have hA (j) : #(A' j) ≤ #T := by
    apply mk_range_le.trans
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' le_rfl hk).trans_eq (mul_eq_self hk)
  have ha (j) (x : X) : (V j x).Eventually (· ∈ (A' j)) :=
    (U x).eventually_mono (htu x) fun i hi =>
      ⟨(⟨i,(x.property.2.1 i hi).1⟩,x.val.1 i),rfl⟩
  have htop (j) (hj : j ∈ F) (x : X) : (V j x).Eventually (· ∈ (B (τ j))) :=
    (U x).eventually_mono (htu x) fun i hi => (x.property.2.1 i hi).2.2 j hj
  have hlo (j) (hj : j ∈ F) (ν) (hν : ν < τ j) :
      ∃ l, ∀ x ∈ S l, (V j x).Small (· ∈ (B ν)) := by
    have hh : W.Eventually fun z => d j z ∉ B ν := by
      have ht' : (W.pushforward (d j)).Small (· ∈ (B ν)) :=
        ((hw.pushforward _).small_iff_not_eventually _).mpr fun h =>
          hν.not_ge (hB.tcf_le_of_mem (hw.pushforward _) (hc j hj) h)
      exact W.subset_small ht' fun _ h => not_not.mp h
    refine ⟨⟨{z | d j z ∉ B ν},hh⟩,fun x hx => ?_⟩
    exact (U x).subset_small (htu x) fun i hi hq => hx i hq hi
  obtain ⟨Y,f,D,hY,hD,_,htf⟩ := finite_joint_localization hne hd hk (fun j _ => hA j)
    hr ht hp hB (fun j _ => hv j) (fun j _ => ha j) htop hlo l₀
  refine ⟨Y,fun y => (f y).val.2,fun y => (f y).val.1,D,fun j y => c j (f y),hY,hD,
    fun y => (f y).property.1,fun y i hi => ((f y).property.2.1 i hi).2.1,
    fun j hj => ⟨fun y => hstable j hj (f y),?_⟩⟩
  obtain ⟨ρ,_,hρ⟩ := ultra_tcf_indexed (fun y => hreg j (f y)) hD
  have eq := unique_tcf _ (fubini_tcf hr (fun i => hY.trans_lt (ht i)) _
    (fun y => hv j (f y)) (fun y => htc j (f y)) hD hρ) (htf j hj)
  exact eq ▸ hρ

end InfinitaryCombinatorics.PCF

/-!
# One height graph realizes a joint pcf type

Fix an ultrafilter on pairs and any family of at most κ observables
with values in a progressive array. Here κ is the least size of a
positive set of sites, and is infinite. All the true cofinalities
can be realized on one graph, inside any one prescribed large set of
pairs, while preserving up to κ further large sets separately. This is not an equality of the old and new ultrafilters.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {T : Set I} {W : Ideal (I × ℕ)} {R : Set (I × ℕ)}
  {τ : J → Cardinal.{u}} {d : J → I × ℕ → A}
  {P : (I → ℕ) → Prop} {Z : J → Set (I × ℕ)}

private theorem finset_outer_law (J : Type u) :
    ∃ D : Ideal (Finset J), D.IsUltrafilterDual ∧
      ∀ j : J, D.Eventually fun F => j ∈ F := by
  classical
  let L : Ideal (Finset J) := {
    Small := fun S => ∃ G : Finset J, ∀ F, G ⊆ F → ¬ S F
    empty_small := ⟨∅,fun _ _ h => h⟩
    subset_small := by
      rintro A B ⟨G,hG⟩ h
      exact ⟨G,fun F hF hB => hG F hF (h _ hB)⟩
    union_small := by
      rintro A B ⟨G,hG⟩ ⟨H,hH⟩
      exact ⟨G ∪ H,fun F hf => not_or_intro (hG F (Finset.union_subset_iff.mp hf).1)
        (hH F (Finset.union_subset_iff.mp hf).2)⟩ }
  have hl : L.IsProper := by
    rintro ⟨G,hG⟩
    exact hG G (fun _ h => h) trivial
  obtain ⟨D,hd,h⟩ := exists_ultrafilterDual_ideal_extending L hl
  exact ⟨D,hd,fun j => h _ ⟨{j},fun _ he hn => hn (he (Finset.mem_singleton_self j))⟩⟩

/-- Use any admissible method of matching at most κ prescriptions on
κ sites apiece. No regularity of κ or separation of the observables. -/
theorem graph_law_of_refinement (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hB : JechSystem a B) (hk : ℵ₀ ≤ #T) (ht : ∀ i, #T < a i)
    (hw : W.IsUltrafilterDual) (he : W.Eventually fun z => z.1 ∈ T)
    (hm : ∀ S : Set I, (W.pushforward Prod.fst).Eventually (· ∈ S) → #T ≤ #S)
    (hR : W.Eventually (· ∈ R)) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (· ∈ (Z j)))
    (hc : ∀ j, HasTrueCofinality (frame a (W.pushforward (d j))) (length (τ j)))
    (hf : ∀ (X : Type u) [Nonempty X] (Q : X → Set I) (w : X → I → ℕ),
      #X ≤ #T → (∀ x, #T ≤ #(Q x)) → (∀ x, ∀ i ∈ Q x, (i,w x i) ∈ R) →
      ∃ g, P g ∧ ∀ x, #T ≤ #{i ∈ Q x | g i = w x i}) :
    ∃ (g : I → ℕ) (U : Ideal I), P g ∧ U.IsUltrafilterDual ∧
      U.Eventually (fun i => (i,g i) ∈ R) ∧
      (∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S) ∧
      (∀ j, U.Eventually fun i => (i,g i) ∈ Z j) ∧
      ∀ j, HasTrueCofinality (frame a (U.pushforward fun i => d j (i,g i))) (length (τ j)) := by
  classical
  let M (F : Finset J) := {z ∈ R | ∀ j ∈ F, z ∈ Z j}
  have hM (F) : W.Eventually (· ∈ (M F)) := by
    induction F using Finset.induction_on with
    | empty => exact W.eventually_mono hR fun _ h => ⟨h,by simp⟩
    | @insert j F _ ih =>
      apply W.eventually_mono (W.eventually_and (hz j) ih)
      rintro _ ⟨h,h₁,h₂⟩
      refine ⟨h₁,fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact h
      exact h₂ _ hi
  choose Y Q w D b hY hD hQ hwQ hb using fun F : Finset J =>
    joint_graph_traces hr hp hB hk ht hw he hm (hM F) F (fun j _ => hc j)
  let X := Σ F : Finset J, Y F
  have hx : #X ≤ #T := by
    have hj' : #(Finset J) ≤ #T := by
      rcases finite_or_infinite J with h|h
      · letI := Fintype.ofFinite J
        exact (lt_aleph0_of_finite _).le.trans hk
      exact (mk_finset_of_infinite J).trans_le hj
    dsimp [X]
    rw [mk_sigma]
    exact (sum_le_sum _ (fun _ : Finset J => #T) hY).trans
      ((sum_const' _ _).trans_le ((mul_le_mul' hj' le_rfl).trans_eq (mul_eq_self hk)))
  haveI : Nonempty X := by
    by_contra hn
    exact (hD ∅).1.not_eventually_false ((D ∅).eventually_of_forall
      (fun y => hn ⟨⟨∅,y⟩⟩))
  obtain ⟨g,hg,hmatch⟩ := hf X (fun x => Q x.1 x.2) (fun x => w x.1 x.2)
    hx (fun x => hQ x.1 x.2) (fun x i hi => (hwQ x.1 x.2 i hi).1)
  choose V hv hvQ hsize using fun F y => full_size_ultra hk (hmatch ⟨F,y⟩)
  let W' (F) := (D F).fubini (V F)
  have hu (F) : (W' F).IsUltrafilterDual := (hD F).fubini _ (hv F)
  obtain ⟨E,hE,hl⟩ := finset_outer_law J
  refine ⟨g,E.fubini W',hg,hE.fubini _ hu,?_,?_,?_,?_⟩
  · apply E.eventually_of_forall
    intro F
    apply (D F).eventually_of_forall
    intro y
    exact (V F y).eventually_mono (hvQ F y) fun i hi =>
      (show (i,g i) ∈ R from hi.2.symm ▸ (hwQ F y i hi.1).1)
  · intro S hs
    by_contra h
    exact hE.1.not_eventually_false (E.eventually_mono hs fun F hF =>
      (hD F).1.not_eventually_false ((D F).eventually_mono hF fun y h' => h (hsize F y S h')))
  · intro j
    apply E.eventually_mono (hl j)
    intro F hjF
    apply (D F).eventually_of_forall
    intro y
    exact (V F y).eventually_mono (hvQ F y) fun i hi =>
      (show (i,g i) ∈ Z j from hi.2.symm ▸ (hwQ F y i hi.1).2 _ hjF)
  intro j
  let q (i : I) := d j (i,g i)
  apply hB.tcf_sum_of_eventually hr hp hE (V := fun F => (W' F).pushforward q)
    (fun F => (hu F).pushforward _)
  apply E.eventually_mono (hl j)
  intro F hjF
  apply fubini_tcf hr (fun i => (hY F).trans_lt (ht i))
    (fun y => (V F y).pushforward q) (fun y => (hv F y).pushforward _)
    _ (hD F) (hb F j hjF).2
  intro y
  apply FullStableTrace.read_uniform _ hr hp hB (hv F y) (hvQ F y) (hsize F y)
  refine ⟨hmatch ⟨F,y⟩,fun S hs hS => ?_⟩
  have hq : (fun i => d j (i,w F y i)) '' S ⊆ q '' S := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hi,congrArg (fun n => d j (i,n)) (hs hi).2⟩
  exact (((hb F j hjF).1 y).2 S (fun _ hi => (hs hi).1) hS).mono hq

/-- Realize all prescribed labels by a single-valued height graph. -/
theorem simultaneous_graph_law (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hB : JechSystem a B) (hk : ℵ₀ ≤ #T) (ht : ∀ i, #T < a i)
    (hw : W.IsUltrafilterDual) (he : W.Eventually fun z => z.1 ∈ T)
    (hm : ∀ S : Set I, (W.pushforward Prod.fst).Eventually (· ∈ S) → #T ≤ #S)
    (hR : W.Eventually (· ∈ R)) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (· ∈ (Z j)))
    (hc : ∀ j, HasTrueCofinality (frame a (W.pushforward (d j))) (length (τ j))) :
    ∃ (g : I → ℕ) (U : Ideal I), U.IsUltrafilterDual ∧
      U.Eventually (fun i => (i,g i) ∈ R) ∧
      (∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S) ∧
      (∀ j, U.Eventually fun i => (i,g i) ∈ Z j) ∧
      ∀ j, HasTrueCofinality (frame a (U.pushforward fun i => d j (i,g i))) (length (τ j)) := by
  obtain ⟨g,U,_,hu⟩ := graph_law_of_refinement (P := fun _ => True)
    hr hp hB hk ht hw he hm hR hj hz hc (by
      intro X inst Q w hx hQ _
      obtain ⟨g,hg⟩ := full_graph_refinement hk hx Q hQ w
      exact ⟨g,trivial,hg⟩)
  exact ⟨g,U,hu⟩

end InfinitaryCombinatorics.PCF

/-!
# Reading a joint graph law on the original index sets

A readout may identify sites. Both domains and every fibre have
size strictly smaller than all the regular coordinates. In particular
a constant observable is allowed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J A : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {T : Set I} {W : Ideal (I × ℕ)} {R : Set (I × ℕ)}
  {Z : J → Set (I × ℕ)}
  {P : (I → ℕ) → Prop}

/-- Every readout is preserved as an actual equality of true
cofinalities, without requiring the target below a bound. -/
theorem graph_readouts (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hB : JechSystem a B) (hk : ℵ₀ ≤ #T) (hi : ∀ i, #I < a i)
    (hw : W.IsUltrafilterDual) (he : W.Eventually fun z => z.1 ∈ T)
    (hm : ∀ S : Set I, (W.pushforward Prod.fst).Eventually (· ∈ S) → #T ≤ #S)
    (hR : W.Eventually (· ∈ R)) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (· ∈ (Z j)))
    (d : J → I × ℕ → A)
    (hf : ∀ (X : Type u) [Nonempty X] (Q : X → Set I) (w : X → I → ℕ),
      #X ≤ #T → (∀ x, #T ≤ #(Q x)) → (∀ x, ∀ i ∈ Q x, (i,w x i) ∈ R) →
      ∃ g, P g ∧ ∀ x, #T ≤ #{i ∈ Q x | g i = w x i}) :
    ∃ (g : I → ℕ) (U : Ideal I), P g ∧ U.IsUltrafilterDual ∧
      U.Eventually (fun i => (i,g i) ∈ R) ∧
      (∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S) ∧
      (∀ j, U.Eventually fun i => (i,g i) ∈ Z j) ∧
      ∀ j (ν : Cardinal.{u}), HasTrueCofinality (frame (a ∘ d j) W) (length ν) ↔
        HasTrueCofinality (frame (fun i => a (d j (i,g i))) U) (length ν) := by
  choose τ _ hc using fun j => ultra_tcf_indexed hr (hw.pushforward (d j))
  have hI : ℵ₀ ≤ #I := hk.trans (mk_set_le _)
  have hi' (i) : #(I × ℕ) < a i := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' le_rfl hI).trans_lt ((mul_eq_self hI).trans_lt (hi i))
  obtain ⟨g,U,hg,hu,hs,hk',hz',ht⟩ :=
    graph_law_of_refinement hr hp hB hk (fun i => (mk_set_le _).trans_lt (hi i))
      hw he hm hR hj hz hc hf
  refine ⟨g,U,hg,hu,hs,hk',hz',fun j ν => ?_⟩
  have hW := (readout_tcf_iff (d j) hr hi' hw _).mp (hc j)
  have hU := (readout_tcf_iff (fun i => d j (i,g i)) hr hi hu _).mp (ht j)
  exact ⟨fun h => unique_tcf _ hW h ▸ hU,fun h => unique_tcf _ hU h ▸ hW⟩

end InfinitaryCombinatorics.PCF

/-!
# Real joint laws for the finite-row obstruction in Sh:805, 2.7

The source, packet and original terminal labels are retained in
addition to all the prescribed readouts. A readout may be the terminal
coordinate of the *replacement* site, an unshifted fixed row, or
any other map of the pair. Its label need not be the bad label.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J : Type u} {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}
  {p : I → ℕ → I} {F : ℕ → Set I} {T : Set I} {R : Set (I × ℕ)}
  {U : Ideal I} {D : Ideal ℕ} {W : Ideal (I × ℕ)} {χ τ : Cardinal.{u}}
  {Z : J → Set (I × ℕ)} {P : (I → ℕ) → Prop}

/-- The same new site ultrafilter reads both the bad triple and
a prescribed family of observables with their original values. -/
structure PacketReadouts (k : I → Cardinal.{u}) (F : ℕ → Set I) (p : I → ℕ → I)
    (τ : Cardinal.{u}) (W : Ideal (I × ℕ)) (d : J → I × ℕ → I × ℕ)
    (Z : J → Set (I × ℕ)) (V : Ideal I) (g : I → ℕ) : Prop where
  packet : SinglePacketGraph k F p V (fun _ => univ) τ g
  keep : ∀ j, V.Eventually fun i => (i,g i) ∈ Z j
  readout : ∀ j (ν : Cardinal.{u}),
    HasTrueCofinality (frame (rowArray k ∘ d j) W) (length ν) ↔
      HasTrueCofinality (frame (fun i => rowArray k (d j (i,g i))) V) (length ν)

theorem CoupledPacket.readouts_of_refinement (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hT : ℵ₀ ≤ #T) (he : U.Eventually (· ∈ T)) (hm : ∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S)
    (hR : W.Eventually (· ∈ R)) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (· ∈ (Z j)))
    (d : J → I × ℕ → I × ℕ)
    (hf : ∀ (X : Type u) [Nonempty X] (Q : X → Set I) (w : X → I → ℕ),
      #X ≤ #T → (∀ x, #T ≤ #(Q x)) → (∀ x, ∀ i ∈ Q x, (i,w x i) ∈ R) →
      ∃ g, P g ∧ ∀ x, #T ≤ #{i ∈ Q x | g i = w x i}) :
    ∃ (g : I → ℕ) (V : Ideal I), P g ∧ PacketReadouts k F p τ W d Z V g ∧
      V.Eventually (fun i => i ∈ T ∧ (i,g i) ∈ R) ∧
      ∀ S : Set I, V.Eventually (· ∈ S) → #T ≤ #S := by
  classical
  let L := Option (Option (Option J))
  let r : L → I × ℕ → I × ℕ
    | none => fun z => (z.1,0)
    | some none => fun z => (z.1,z.2+1)
    | some (some none) => fun z => packetCoord p z.1 z.2
    | some (some (some j)) => d j
  let A : L → Set (I × ℕ)
    | some (some (some j)) => Z j
    | _ => univ
  have ha : ∀ j, W.Eventually (· ∈ (A j))
    | none | some none | some (some none) => W.eventually_of_forall (fun _ => trivial)
    | some (some (some j)) => hz j
  have hlo {X : Type u} (hx : #X ≤ #T) : #(Option X) ≤ #T :=
    mk_option.trans_le ((add_le_add hx le_rfl).trans_eq (add_one_eq hT))
  have hl : #L ≤ #T := hlo (hlo (hlo hj))
  have he' : W.Eventually fun z => z.1 ∈ T := by
    rw [← h.left] at he
    exact he
  have hm' : ∀ S : Set I, (W.pushforward Prod.fst).Eventually (· ∈ S) → #T ≤ #S :=
    h.left.symm ▸ hm
  have hr := rowArray_regular hk
  have hi (z : I × ℕ) : #I < rowArray k z := by
    rcases z with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  let M := {z : I × ℕ | z.1 ∈ T ∧ z ∈ R ∧ p z.1 z.2 ∈ F z.2}
  have hM : W.Eventually (· ∈ M) := W.eventually_and he' (W.eventually_and hR h.entry)
  obtain ⟨g,V,hg,hv,hs,hmv,hz',hc⟩ :=
    graph_readouts (P := P) hr (rowArray_progressive hk hp) hB hT hi h.ultra he' hm'
      hM hl ha r (fun X _ Q w hx hq hr' =>
        hf X Q w hx hq (fun x i h' => (hr' x i h').2.1))
  have h₀ : HasTrueCofinality (frame (rowArray k ∘ r none) W) (length τ) := by
    let z (i : I) : I × ℕ := (i,0)
    have hc₀ : HasTrueCofinality (frame (rowArray k ∘ z) U) (length τ) := ht
    have hsrc := (readout_tcf_iff z hr hi hu τ).mpr hc₀
    rw [← h.left] at hsrc
    exact (readout_tcf_iff (r none) hr (rowArray_progressive hk hp) h.ultra τ).mp hsrc
  exact ⟨g,V,hg,⟨⟨hv,V.eventually_mono hs (fun _ h' => ⟨trivial,h'.2.2⟩),
    (hc none τ).mp h₀,(hc (some none) τ).mp h.source,
    (hc (some (some none)) τ).mp h.target⟩,fun j => hz' (some (some (some j))),
    fun j => hc (some (some (some j)))⟩,
    V.eventually_mono hs (fun _ h' => ⟨h'.1,h'.2.1⟩),hmv⟩

/-- No countability or regularity hypothesis on the support. -/
theorem CoupledPacket.readouts (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hT : ℵ₀ ≤ #T) (he : U.Eventually (· ∈ T)) (hm : ∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S)
    (hR : W.Eventually (· ∈ R)) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (· ∈ (Z j)))
    (d : J → I × ℕ → I × ℕ) :
    ∃ (g : I → ℕ) (V : Ideal I), PacketReadouts k F p τ W d Z V g ∧
      V.Eventually (fun i => i ∈ T ∧ (i,g i) ∈ R) ∧
      ∀ S : Set I, V.Eventually (· ∈ S) → #T ≤ #S := by
  obtain ⟨g,V,_,h'⟩ := h.readouts_of_refinement (P := fun _ => True)
    hk hp hB hu ht hT he hm hR hj hz d (by
      intro X inst Q w hx hQ _
      obtain ⟨g,hg⟩ := full_graph_refinement hT hx Q hQ w
      exact ⟨g,trivial,hg⟩)
  exact ⟨g,V,h'⟩

/-- At countable support interpolate strictly in *any* prescribed
injective ranking of the chosen support. -/
theorem CoupledPacket.strict_readouts (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hB : JechSystem (rowArray k) B)
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hT : #T = ℵ₀) (he : U.Eventually (· ∈ T)) (hm : ∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S)
    (hR : W.Eventually (· ∈ R)) (hj : #J ≤ #T) (hz : ∀ j, W.Eventually (· ∈ (Z j)))
    (d : J → I × ℕ → I × ℕ) (r : I → ℕ) (hr : InjOn r T) :
    ∃ (g : ℕ → ℕ) (V : Ideal I), StrictMono g ∧ PacketReadouts k F p τ W d Z V (g ∘ r) ∧
      V.Eventually (fun i => i ∈ T ∧ (i,g (r i)) ∈ R) ∧
      ∀ S : Set I, V.Eventually (· ∈ S) → #T ≤ #S := by
  have hu' : ∀ _ : ℕ, IsCofinal (univ : Set ℕ) := fun _ n => ⟨n,trivial,le_rfl⟩
  obtain ⟨b,hb⟩ := strict_height_refinement r _ hu'
  let M := {z : I × ℕ | z.1 ∈ T ∧ z ∈ R ∧ b (r z.1) < z.2}
  have hM : W.Eventually (· ∈ M) := W.eventually_and (show W.Eventually fun z => z.1 ∈ T by
    rw [← h.left] at he; exact he) (W.eventually_and hR (h.above (b ∘ r)))
  let P := {w : I → ℕ | ∃ g : ℕ → ℕ, StrictMono g ∧ w = g ∘ r}
  obtain ⟨w,V,⟨g,hg,rfl⟩,hv,hs,hv'⟩ := h.readouts_of_refinement (P := (· ∈ P))
    hk hp hB hu ht hT.ge he hm hM hj hz d (by
      intro X inst Q w hx hQ ha
      obtain ⟨g,hg,_,hmatch⟩ := hb X Q w (hx.trans_eq hT) (fun x => hT.ge.trans (hQ x))
        (fun x => hr.mono (fun i hi => (ha x i hi).1))
        (fun x i hi => ⟨trivial,(ha x i hi).2.2.le⟩)
      exact ⟨g ∘ r,⟨g,hg,rfl⟩,fun x => hT.le.trans (hmatch x)⟩)
  exact ⟨g,V,hg,hv,V.eventually_mono hs fun _ h' => ⟨h'.1,h'.2.2.1⟩,hv'⟩

end InfinitaryCombinatorics.PCF
