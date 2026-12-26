import MorassTwoOperations
import MorassCompletion
import FineChain
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # One family of branches for an upper successor

Use choice inside the model twice. First select one left embedding
per actual lower arrow and adjoin the prescribed right embedding.
Then select a single product code for each pair of factors. This
controls the cardinality of the set of codes, including in the presence
of arbitrary entries outside a source truncation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

/-- The last family contains the given code literally. -/
structure BranchFamily (D a b m R : M.Domain) : Prop where
  right : M.mem m R
  map : ∀ f, M.mem f R → Embedding_d D a b f
  left : ∀ e, Leg_d D a b e → ∃ f, M.mem f R ∧ Left_d D a b e f
  classify : ∀ f, M.mem f R → f = m ∨ ∃ e, Left_d D a b e f

/-- Uniformize only on the actual lower fibre at a. The right code
need not be in the bound K used to select the left codes. -/
theoremₛ Space.branch_family (bound : Space D N W K) (ctx : Stage Z D N)
    (base : Base Z ω κ) (bn : M.mem b N) (light : Light_d (pairs Z) κ D b)
    (ab : M.mem a b) (em : Embedding_d D a b m) :
    ∃ R, BranchFamily D a b m R ∧ Few_d (pairs Z) κ R := by
  let I := pairs Z
  obtain ⟨v,B,cell⟩ := ctx.cell bn
  obtain ⟨E,fib,small⟩ := light _ _ cell _ ab
  obtainₛ Y, add := ⟪E ∪ K⟫
  obtainₛ T, _graph, read := ⟪e, f ∈ Y | Embedding_d(D,a,b,f) ∧ Left_d(D,a,b,e,f)⟫ using I
  have total (e) (he : M.mem e E) : ∃ f, M.mem f K ∧ M.PairMember I e f T := by
    have leg : Leg_d D a b e := ⟨ab,v,B,cell,(fib e).mp he⟩
    obtain ⟨f,fk,p,q⟩ := bound.left ctx bn leg
    exact ⟨f,fk,(read e f).mpr ⟨(add _).mpr (.inl he),(add _).mpr (.inr fk),p,q⟩⟩
  obtain ⟨G,fn,legal⟩ := ZFC.uniformize_l I base.choice total
  obtainₛ L, ran := ⟪ranₛ(G)⟫ using I
  obtainₛ O, one := ⟪{m}⟫
  obtainₛ R, unionR := ⟪L ∪ O⟫
  have shape (f) (fr : M.mem f R) :
      f = m ∨ Embedding_d D a b f ∧ ∃ e, Left_d D a b e f := by
    rcases (unionR _).mp fr with h|h
    · obtain ⟨e,ef⟩ := (ran _).mp h
      obtain ⟨_,_,r,s⟩ := (read e f).mp (legal _ _ ef)
      exact .inr ⟨r,e,s⟩
    exact .inl ((one _).mp h)
  have so : Few_d I κ O := base.one fun _ _ x y =>
    ((one _).mp x).trans ((one _).mp y).symm
  refine ⟨R,⟨(unionR _).mpr (.inr ((one _).mpr rfl)),?_,?_,?_⟩,
    base.union (small.subsize (Fine.range_small base.choice fn ran)) so unionR⟩
  · intro f fr
    rcases shape f fr with rfl|p
    · exact em
    exact p.1
  · intro e leg
    have ee := (fib e).mpr (ctx.entry bn cell (show Map_d D a b e from leg))
    obtain ⟨f,_,h⟩ := fn.2.2 _ ee
    exact ⟨f,(unionR _).mpr (.inl ((ran _).mpr ⟨e,h⟩)),((read _ _).mp (legal _ _ h)).2.2.2⟩
  intro f fr
  rcases shape f fr with e|⟨_,p⟩
  · exact .inl e
  exact .inr p

/-- A selector for nonempty internal subsets of the fixed code set. -/
def CodeSelector (K C : M.Domain) : Prop :=
  ∀ T, M.MemberSubset T K → (∃ f, M.mem f T) →
    ∃ f, M.mem f T ∧ Rd_entry_d T f C ∧ ∀ g, M.mem g T → Rd_entry_d T g C → g = f

set_predicate PickProduct_d / morassTwoPickProduct_m (D K C x b p q f) in M :=
  ⟪∃ T, (∀ t, t ∈ T ↔ t ∈ K ∧ Embedding_d(D,x,b,t) ∧ Vertical_d(D,x,p,q,t)) ∧
    f ∈ T ∧ rd_entry0_sat_l(T,f,C)⟫

theoremₛ PickProduct_d.read (h : PickProduct_d D K C x b p q f) :
    M.mem f K ∧ Embedding_d D x b f ∧ Vertical_d D x p q f := by
  obtain ⟨T,cut,m,_⟩ := h
  exact (cut f).mp m

theoremₛ PickProduct_d.unique (h : PickProduct_d D K C x b p q f)
    (r : PickProduct_d D K C x b p q g) (Z : M.Models ZF) (sel : CodeSelector K C) :
    f = g := by
  obtain ⟨T,cut,m,c⟩ := h
  obtain ⟨U,cut',n,d⟩ := r
  obtain rfl := Z.1.eq_of_same_members T U (fun t => (cut t).trans (cut' t).symm)
  obtain ⟨_,_,_,eq⟩ := sel _ (fun t u => ((cut t).mp u).1) ⟨f,m⟩
  exact (eq f m c).trans (eq g n d).symm

theoremₛ Space.pick_product (bound : Space D N W K) (ctx : Stage Z D N)
    (sel : CodeSelector K C) (xn : M.mem x N) (bn : M.mem b N)
    (ep : Embedding_d D x a p) (eq : Embedding_d D a b q) :
    ∃ f, PickProduct_d D K C x b p q f := by
  obtainₛ T, cut := ⟪t ∈ K | Embedding_d(D,x,b,t) ∧ Vertical_d(D,x,p,q,t)⟫
  obtain ⟨g,m,h,v⟩ := bound.multiply ctx xn bn ep eq
  obtain ⟨f,n,c,_⟩ := sel T (fun t l => ((cut t).mp l).1) ⟨g,(cut g).mpr ⟨m,h,v⟩⟩
  exact ⟨f,T,cut,n,c⟩

/-- No assumption about the positions of earlier upper endpoints is
needed. The set of regressive coordinates would have a least member. -/
theoremₛ Embedding_d.source_le (p : Embedding_d D x a f) (Z : M.Models ZF)
    (ox : M.IsOrdinal x) (oa : M.IsOrdinal a) : Le_d x a := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oa with eq|lt|lt
  · exact .inl eq
  · exact .inr lt
  obtainₛ F, read := ⟪t ∈ x | ∃ r ∈ t, Level_d(f,t,r)⟫
  obtain ⟨u,_,au,_⟩ := p.fn.level (.inr lt)
  obtain ⟨t,h,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨a,(read _).mpr ⟨lt,u,p.lt lt au,au⟩⟩
  obtain ⟨tx,r,rt,tr⟩ := (read t).mp h
  have rx := ox.transitive _ tx _ rt
  obtain ⟨z,_,rz,_⟩ := p.fn.level (.inr rx)
  exact (min r ((read _).mpr ⟨rx,z,p.2.1.2.1 _ _ _ _ rt (.inr tx) rz tr,rz⟩) rt).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
