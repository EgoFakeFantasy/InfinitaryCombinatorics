import Formalizations.CHBracket.OfferRows
import Formalizations.CHBracket.AddRow

/-!
# A single table for the tests of eligibility

Rows for conditions and guards may be changed on a null set in the
inner variable. The resulting rows in the outer variable are exact,
so that a short intersection of them is justified.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {M : Hull κ} {I : Type} [OrderBot (Stage κ)] [M.Prepared] [M.Levels] [M.Basic]
  [M.Requests] [M.Logic]

def rawOffer (M : Hull κ) [M.Prepared] [M.Levels]
    (u : Stage κ → P κ) (w : Stage κ → Guard (Stage κ))
    (b : Stage κ → B κ) (a : P κ) :=
  ∀ᶠ j in M.U, solvable ((M.level ⊥ j,w j),(u j,a),b j)

theorem offer_grid {F : Stage κ → Stage κ → P κ} {G : Stage κ → Stage κ → Guard (Stage κ)}
    {b : Stage κ → Stage κ → B κ} (u : M.Grid F) (w : M.Grid G) (h : M.Grid b) :
    M.Grid (fun k i => certified (M.rawOffer (F ((indices M.inaccessible).symm k).1)
      (G ((indices M.inaccessible).symm k).2) (b i))) := by
  apply Local.certified (D := flatten M.inaccessible (fun k i =>
    M.rawOffer (F ((indices M.inaccessible).symm k).1) (G ((indices M.inaccessible).symm k).2) (b i)))
  intro f a ef ea
  have z := M.compose M.left ef
  have l := Requests.pairL.grid (M.level_good ⊥).secondCol (w.diagonal (M.compose M.right z))
  have p := Requests.pairP.grid (u.diagonal (M.compose M.left z)) ea.firstCol
  have r := Requests.pairR.grid l (Requests.pairB.grid p (h.diagonal (M.compose M.right ef)))
  exact (Requests.test.grid r).limit

theorem offer_tests {q : I → M.Star} {g : I → Guard M.Later}
    {b : Stage κ → Stage κ → B κ} (hq : M.Represented (fun x => M.sample (q x)))
    (hg : M.Represented (fun x => M.guardAt (g x))) (h : M.Grid b) :
    M.Listed (fun x i => certified (Offers (q x) (g x) (M.H (b i)))) := by
  obtain ⟨v,⟨d,F,u,ev⟩,p⟩ := hq
  obtain ⟨t,⟨e,G,w,et⟩,l⟩ := hg
  refine ⟨fun x => indices M.inaccessible (d x,e x),_,offer_grid u w h,?_⟩
  intro x
  funext i
  simp only [Equiv.symm_apply_apply,ev,et]
  apply congrArg certified
  funext a
  rw [propext (offers_iff (q x) (g x) (h.row i) a)]
  apply propext
  apply eventually_congr
  filter_upwards [p x,l x] with j y z
  rw [y,z]
  rfl

theorem eligibility_tests {q : I → M.Star} {g : I → Guard M.Later}
    {b : Stage κ → Stage κ → B κ} (p : M.Star)
    (hq : M.Represented (fun x => M.sample (q x)))
    (hg : M.Represented (fun x => M.guardAt (g x))) (h : M.Grid b) :
    M.Listed (fun x i => active p i ⊓ cone (q x).base ≤ certified (Offers (q x) (g x) (M.H (b i)))) := by
  have l : M.Good (active p) := Basic.cone (M.sample_good p)
  have k := (Logic.enumB (M := M)).constants (fun x => cone (q x).base)
  have a := l.repeated.map₂ (g := (· ⊓ ·)) k (Basic.inf (M := M))
  exact a.map₂ (g := (· ≤ ·)) (offer_tests hq hg h) (Logic.leB (M := M))

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
