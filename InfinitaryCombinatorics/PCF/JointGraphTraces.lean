import InfinitaryCombinatorics.PCF.JointLocalization
import InfinitaryCombinatorics.PCF.UniformGraphTrace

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
    (hm : ∀ S : Set I, (W.pushforward Prod.fst).Eventually S → #T ≤ #S)
    (hR : W.Eventually R) (F : Finset J)
    (hc : ∀ j ∈ F, HasTrueCofinality (frame a (W.pushforward (d j))) (length (τ j))) :
    ∃ (Y : Type u) (P : Y → Set I) (w : Y → I → ℕ) (D : Ideal Y) (b : J → Y → Cardinal.{u}),
      #Y ≤ #T ∧ D.IsUltrafilterDual ∧ (∀ y, #T ≤ #(P y)) ∧
      (∀ y, ∀ i ∈ P y, (i,w y i) ∈ R) ∧ ∀ j ∈ F,
        (∀ y, FullStableTrace a (fun i => d j (i,w y i)) #T (P y) (b j y)) ∧
        HasTrueCofinality (frame (b j) D) (length (τ j)) := by
  classical
  let M := {z : I × ℕ | z.1 ∈ T ∧ z ∈ R ∧ ∀ j ∈ F, d j z ∈ B (τ j)}
  have hM : W.Eventually M := by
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
  let L := {Z : Set (I × ℕ) // W.Eventually Z}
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
  have ha (j) (x : X) : (V j x).Eventually (A' j) :=
    (U x).eventually_mono (htu x) fun i hi =>
      ⟨(⟨i,(x.property.2.1 i hi).1⟩,x.val.1 i),rfl⟩
  have htop (j) (hj : j ∈ F) (x : X) : (V j x).Eventually (B (τ j)) :=
    (U x).eventually_mono (htu x) fun i hi => (x.property.2.1 i hi).2.2 j hj
  have hlo (j) (hj : j ∈ F) (ν) (hν : ν < τ j) :
      ∃ l, ∀ x ∈ S l, (V j x).Small (B ν) := by
    have hh : W.Eventually fun z => d j z ∉ B ν := by
      have ht' : (W.pushforward (d j)).Small (B ν) :=
        ((hw.pushforward _).small_iff_not_eventually _).mpr fun h =>
          hν.not_ge (hB.tcf_le_of_mem (hw.pushforward _) (hc j hj) h)
      exact W.subset_small ht' fun _ h => not_not.mp h
    refine ⟨⟨_,hh⟩,fun x hx => ?_⟩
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
