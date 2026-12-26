import Formalizations.CHBracket.ManyInputs

/-!
# One ground test sequence for all the fibres over the new base

Localize all the tables, then colour each finite list of their
entries at once. At each stage one input bit remains free after
prescribing the answer to the clopen test.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace FibreTests
variable {f : A Λ → X → X}

structure Splits (f : A Λ → X → X) (V : Tests) (s : ℕ → ℕ) : Prop where
  growth : StrictMono s
  varies : Continuous fun z : A Λ × X => f z.1 z.2
  depends : ∀ n x y z, Agree (s (n+1)) y z → V n (f x y) = V n (f x z)
  both : ∀ n x (a : Word (s n+1)) b, ∃ y, clip (s n+1) y = a ∧ V n (f x y) = b

omit [LinearOrder Λ] in
theorem one_test (n m l : ℕ) {g : A Λ → X → X}
    (many : ∀ x a, 2 * capacity n m ≤ (table g (m+1) (2 * capacity n m) l x a).card)
    (small : ∃ B : Finset (Word (m+1) → Finset (Word l)), B.card ≤ width n ∧
      ∀ x, table g (m+1) (2 * capacity n m) l x ∈ B) :
    ∃ T : Test, (∀ y z, Agree l y z → T y = T z) ∧
      ∀ x (a : Word (m+1)) b, ∃ y, clip (m+1) y = a ∧ T (g x y) = b := by
  obtain ⟨B,hB,use⟩ := small
  let F := (B ×ˢ (Finset.univ : Finset (Word (m+1)))).image (fun e => e.1 e.2)
  have bound : F.card ≤ capacity n m := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product,Finset.card_univ]
    exact Nat.mul_le_mul_right _ hB
  obtain ⟨c,ok⟩ := TestStep.color_list F _ bound
  have co : Continuous c := continuous_of_discreteTopology
  refine ⟨⟨c ∘ clip l,co.comp (TestStep.clip_cont _)⟩,fun _ _ e => congrArg c e.clip_eq,
    fun x a b => ?_⟩
  have mem : table g (m+1) (2 * capacity n m) l x a ∈ F :=
    Finset.mem_image.mpr ⟨(_,a),Finset.mem_product.mpr ⟨use x,Finset.mem_univ a⟩,rfl⟩
  obtain ⟨w,hw,e⟩ := ok _ mem (many x a) b
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
  exact ⟨inputs a i,prepend.front _ _,e⟩

open Plan
variable {D : Λ → Type} [∀ i, Inhabited (D i)] [OrderBot Λ] [WellFoundedLT Λ]

theorem find_tests (h : PerfectMap f) (p : Full D) :
    ∃ q, ∃ l : q ≤ p, ∃ V s, Splits (f ∘ pull l) V s := by
  obtain ⟨s,grow,many⟩ := levels h
  let W (n) := table f (s n+1) (2 * capacity n (s n)) (s (n+1))
  obtain ⟨q,l,small⟩ := localize p W (fun _ => table_flat h _ _ _)
  choose V dep both using fun n => one_test n (s n) (s (n+1)) (g := f ∘ pull l)
    (fun _ => many n _) (small n)
  exact ⟨q,l,V,s,grow,h.co.comp (((tri_pull l).cont.comp continuous_fst).prodMk continuous_snd),
    fun n x y z e => dep n _ _ (h.lip (pull l x) _ y z e),both⟩

end FibreTests

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
