import InfinitaryCombinatorics.PCF.Characteristic

/-! Transitive generators on the original coordinates. Following the path
construction in PCFAlephOmega4/PcfProject/PcfTransitiveGenerators.lean,
bound every finite composite before choosing the characteristic section.
Lists suffice for paths, even when coordinate labels repeat. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ : Cardinal.{u}} {S T : Set I}

theorem Generates.replace (h : Generates a θ S)
    (hd : (belowIdeal a θ).Small (· ∈ (S \ T : Set I)))
    (ht : (belowIdeal a (Order.succ θ)).Small (· ∈ T)) : Generates a θ T := by
  intro X
  constructor
  · intro hx
    apply (belowIdeal a θ).subset_small ((belowIdeal a θ).union_small ((h X).mp hx) hd)
    intro i hi
    by_cases h' : i ∈ S
    · exact Or.inr ⟨h',hi.2⟩
    · exact Or.inl ⟨hi.1,h'⟩
  · intro hx
    exact (belowIdeal a _).subset_small
      ((belowIdeal a _).union_small (below_mono a (Order.le_succ _) _ hx) ht)
      fun _ hi => or_iff_not_imp_right.mpr fun hn => ⟨hi,hn⟩

theorem first_fiber (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : θ.IsRegular) (he : θ = Order.succ #I) : Generates a θ {i | a i = θ} := by
  obtain ⟨s⟩ := diagonal_support hr h ((Order.lt_succ _).trans_eq he.symm) (belowIdeal a θ)
  apply generator_of_ultra hr hp (small_of_local_scale h (X := {i | a i = θ}) s)
  intro U hu ht hn
  obtain ⟨d⟩ := ht.hasScaleWitness
  obtain ⟨g,hg⟩ := bound_off_fiber hr hp he.symm (mk_length_level θ) hn d.seq
  exact not_cofinal_of_bound hu d.cofinal (g := g) hg

theorem transitive_generators (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ B : I → Set I, (∀ j, Generates a (a j) (B j)) ∧
      ∀ i j, i ∈ B j → B i ⊆ B j := by
  classical
  cases finite_or_infinite I with
  | inl hf =>
    exact ⟨fun j => {i | a i = a j}, fun j => finite_generator a hr _,
      fun _ _ hij _ hki => Eq.trans hki hij⟩
  | inr hinf =>
    let τ := Order.succ #I
    have hτ : τ.IsRegular := isRegular_succ (aleph0_le_mk I)
    obtain ⟨A,hA⟩ := closed_generators_for hr hp a
    let J (j : I) := (belowIdeal a (a j)).localize (· ∈ (A j))
    have sc (j) : Nonempty (PointwiseStrictScale (frame a (J j)) (length (a j))) :=
      (carries_iff hr hp (hr j) _).mpr (hA j).1.small
    let s (j) := Classical.choice (sc j)
    have hJ (j : I) (hj : τ < a j) : (J j).Eventually (fun i => τ < a i) := by
      apply (belowIdeal a (a j)).subset_small (low_labels hr hp (a j))
      intro i hi
      have he : a i ≤ τ := le_of_not_gt hi.1
      exact ⟨he.trans ((Order.le_succ τ).trans (Order.le_succ _)),he.trans_lt hj⟩
    obtain ⟨f,hf⟩ := characteristic_agreement s hr hp hτ (Order.lt_succ _) hJ
    let act (v : Section a) (i : I) := f i (v i)
    let path (j : I) (x : Point (a j)) (p : List I) := p.foldl act (f j x)
    -- The first bound absorbs all paths, the second all starting values.
    choose b hb using fun j x => section_bound hr
      (fun i => (mk_list_eq_mk I).trans_lt (hp i)) (path j x)
    let K (j) := belowIdeal a (Order.succ (a j))
    have bound (j : I) : ∃ v : Section a, ∀ x,
        (frame a (K j)).eventuallyPointwiseLt (b j x) v :=
      progressive_directed hr hp _ _ ((mk_ord_toType _).trans_lt (Order.lt_succ _)) (b j)
    choose v hv using bound
    obtain ⟨seed,hseed⟩ := section_bound hr hp v
    obtain ⟨c,hc,agree⟩ := hf seed
    let R (j : I) := {i | τ < a i ∧ ∃ p, path j (c j) p i = c i}
    have small (j) : (K j).Small (· ∈ (R j)) := by
      apply (K j).subset_small (hv j (c j))
      rintro i ⟨hi,p,he⟩ hw
      have lt := (hb j (c j) p i).trans_le hw.1
      rw [he] at lt
      exact lt.not_ge ((hseed j i).trans (hc i hi)).le
    have gen (j) (hj : τ < a j) : Generates a (a j) (R j) := by
      apply (hA j).1.replace _ (small j)
      apply (belowIdeal a (a j)).subset_small ((J j).eventually_and (hJ j hj) (agree j hj))
      exact fun _ h => ⟨fun he => h.2 ⟨he.1,[],he.2⟩,h.1⟩
    let B (j : I) := if τ < a j then R j else {i | a i = a j}
    refine ⟨B, fun j => ?_,fun i j hij => ?_⟩
    · unfold B
      split
      · exact gen j ‹_›
      · exact first_fiber hr hp (hr j)
          (le_antisymm (le_of_not_gt ‹_›) (Order.succ_le_of_lt (hp j)))
    · by_cases hj : τ < a j
      · simp only [B,if_pos hj] at hij
        obtain ⟨hi,p,he⟩ := hij
        simp only [B,if_pos hi,if_pos hj]
        rintro k ⟨hk,q,hq⟩
        refine ⟨hk,p ++ i :: q,?_⟩
        simp only [path,List.foldl_append,List.foldl_cons,act] at he hq ⊢
        rw [he]
        exact hq
      · simp only [B,if_neg hj,mem_setOf_eq] at hij
        simp only [B,hij,if_neg hj,Subset.refl]

end InfinitaryCombinatorics.PCF
