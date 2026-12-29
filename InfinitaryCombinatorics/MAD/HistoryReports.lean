import InfinitaryCombinatorics.MAD.HistoryFactors

/-!
# Compiling a decision from countably many earlier reports

The decision function is arbitrary. Its value can also be absent.
A dummy question is used in the latter case and all its reports are
suppressed. The number of fresh coordinates is always 𝔟.
-/

namespace InfinitaryCombinatorics.MADTheory.History
open Set Invariants
universe u
variable {k : Kind} {Q : Type u} (D : Q → Test k)

abbrev Message := Σ q, (D q).X

abbrev BitIndex := boundingNumber.ord.ToType

def Responds (G : BitIndex → Probe k (Message D)) (S : Set ℕ) (request : Option Q) : Prop :=
  (request = none → ∀ i, (G i).read S = none) ∧
  ∀ q, request = some q → ∃ t : (D q).X, (D q).limits S t ∧ Reports G S ⟨q,t⟩

theorem compile_decision {A : Type} [Countable A]
    (old : A → Probe k (Message D)) (request : (A → Option (Message D)) → Option Q)
    (fallback : Q) :
    ∃ G : BitIndex → Probe k (Message D), ∀ S : Set ℕ, S.Infinite →
      (∀ a, (old a).test.converges S) → (∀ i, (G i).test.converges S) →
        Responds D G S (request fun a => (old a).read S) := by
  classical
  let : ∀ a, TopologicalSpace (old a).test.X := fun a => (old a).test.top
  let K := ∀ a, (old a).test.X
  have base : Fits k K inferInstance :=
    Fits.pi (fun a => (old a).test.X) (fun a => (old a).test.fits)
  let : FirstCountableTopology K := base.first
  let : T2Space K := base.separated
  let u (n : ℕ) : K := fun a => (old a).test.seq n
  let ask (y : K) := request fun a => (old a).report (y a)
  let key (y : K) := (ask y).getD fallback
  let V (y : K) := (D (key y)).X
  let : ∀ y, TopologicalSpace (V y) := fun y => (D (key y)).top
  let : ∀ y, FirstCountableTopology (V y) := fun y => (D (key y)).fits.first
  let : ∀ y, T2Space (V y) := fun y => (D (key y)).fits.separated
  let v (y : K) : ℕ → V y := (D (key y)).seq
  obtain ⟨Z,T,w,r,good,_,read⟩ := exists_report_coordinates (V := V) u v
  have valid (i : BitIndex) : Fits k (Z i) (T i) := by
    obtain ⟨first,sep,cc,cp,zero⟩ := good i
    exact ⟨first,sep,cc base.countable (fun y => (D (key y)).fits.countable),
      fun h => cp (base.compact h) (fun y => (D (key y)).fits.compact h),
      fun h => zero (base.zero h) (fun y => (D (key y)).fits.zero h)⟩
  let tag (z : Sigma V) : Option (Message D) :=
    if ask z.1 = none then none else some ⟨key z.1,z.2⟩
  let G (i : BitIndex) : Probe k (Message D) :=
    ⟨⟨Z i,T i,valid i,w i⟩,fun p => (r i p).bind tag⟩
  refine ⟨G,fun S inf past future => ?_⟩
  let y : K := fun a => (old a).test.answer S
  have lim : S ∈ convergenceClass u y :=
    (convergenceClass_pi (X := fun a => (old a).test.X)).mpr fun a =>
      (old a).test.limits_answer (past a)
  let p (i : BitIndex) : Z i := (G i).test.answer S
  obtain ⟨t,ht,⟨i,hi⟩,all⟩ := read S inf y lim p fun j => (G j).test.limits_answer (future j)
  have value (j : BitIndex) : (G j).read S = none ∨ (G j).read S = tag ⟨y,t⟩ := by
    change (r j (p j)).bind tag = none ∨ (r j (p j)).bind tag = tag ⟨y,t⟩
    rcases all j with idle | active
    · exact Or.inl (by rw [idle]; rfl)
    exact Or.inr (by rw [active]; rfl)
  have sends : (G i).read S = tag ⟨y,t⟩ := by
    change (r i (p i)).bind tag = tag ⟨y,t⟩
    rw [hi]
    rfl
  change Responds D G S (ask y)
  constructor
  · intro off j
    have silent : tag ⟨y,t⟩ = none := by simp [tag,off]
    exact (value j).elim id (fun h => h.trans silent)
  intro q asked
  have same : key y = q := by simp [key,asked]
  subst q
  have live : ask y ≠ none := by rw [asked]; simp
  have label : tag ⟨y,t⟩ = some ⟨key y,t⟩ := by simp [tag,live]
  exact ⟨t,ht,⟨i,sends.trans label⟩,fun j => (value j).imp_right fun h => h.trans label⟩

end InfinitaryCombinatorics.MADTheory.History
