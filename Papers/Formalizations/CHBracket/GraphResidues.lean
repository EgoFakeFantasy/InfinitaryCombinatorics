import Formalizations.CHBracket.GraphArithmetic

/-!
# The single-set quantifiers for omission modulo three

Identify the internal sentence with omission of the entire ordinary
arithmetic progression on one subset of exactly the required size.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Set Cardinal
open YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Constructible InfinitaryCombinatorics.Constructible.Universe
open InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open Object
open Object.Unordered Modulo YesMetaZFC.SetTheory.Internal

theorem misses {E F R} (e : Space_d E second) (m : Matches I naturals E F R)
    {f : PairColoring OmegaTwo ℕ} (a : Agrees two natPresentation R f)
    (s : Set OmegaTwo) (r : Fin 3) :
    Misses_d I naturals (num 3) F E (two.ofSet s) (num r.val) ↔
      ∀ q : ℕ, f.Omits s (3*q+r.val) := by
  have h (n : ℕ) : (¬ Takes_d I F E (two.ofSet s) (num n)) ↔ f.Omits s n :=
    not_congr ((takes_iff I zf e m (two.contained s) (natPresentation.point n)).trans
      (hit two natPresentation a s n))
  constructor
  · intro b q
    obtain ⟨n,_,div,t⟩ := b _ (natPresentation.point q)
    obtain rfl := (divide q r n).mp div
    exact (h _).mp t
  intro b q hq
  obtain ⟨l,rfl⟩ := (natPresentation.mem _).mp hq
  exact ⟨_,natPresentation.point _,(divide l r _).mpr rfl,(h _).mpr (b l)⟩

theorem literal_residues :
    V.{0}.SatisfiesSentence missingClass ↔ ∀ f : PairColoring OmegaTwo ℕ,
      ∃ s : Set OmegaTwo, #s = ℵ₁ ∧ ∃ r : Fin 3, ∀ q : ℕ, f.Omits s (3*q+r.val) := by
  rw [at_env _ naturals]
  refine (missingClass_sat_l I zf.1 _).trans ⟨?_,?_⟩
  · rintro ⟨w,k,c,E,hw,hk,hc,e,d,_,hd,all⟩ f
    obtain ⟨rfl,rfl,rfl⟩ := sizes hw hk hc
    obtain rfl := num_unique_l zf.1 hd (Modulo.digit 3)
    obtain ⟨R,p,a⟩ := encode two natPresentation f
    obtain ⟨F,b,m⟩ := to_function I zf e p
    obtain ⟨A,sub,eq,r,hr,g⟩ := all F b
    obtain ⟨s,rfl⟩ := two.readSet sub
    obtain ⟨t,rfl⟩ := ((palette 3).mem _).mp hr
    exact ⟨s,(size two _).mp eq,t,(misses e m a s t).mp g⟩
  intro all
  obtain ⟨E,e⟩ := space zf second
  refine ⟨naturals,first,second,E,ordinals.omega,first_cardinal,second_cardinal,e,_,
    natPresentation.point 3,Modulo.digit 3,fun F b => ?_⟩
  obtain ⟨R,p,m⟩ := to_relation zf e b (natPresentation.point 0)
  obtain ⟨f,a⟩ := decode two natPresentation p
  obtain ⟨s,hs,r,g⟩ := all f
  exact ⟨_,two.contained s,(size two _).mpr hs,_,nat_lt.mpr r.isLt,(misses e m a s r).mpr g⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
