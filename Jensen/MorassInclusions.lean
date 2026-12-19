import MorassRecode

/-! # Keeping all earlier identity maps available

When histories carry inclusions, splicing with the first map
preserves them. In a limit diagram an earlier graph may therefore
also be read at every later target.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Includes_d / includesRow_m (D h A) in M :=
  ⟪∀ i ∈ h, ∀ u B, Cell_d(D,i,u,B) → ∃ f, rd_entry0_sat_l(i,f,A) ∧ Fixed_d(u,f)⟫

set_predicate Inclusions_d / inclusions_m (D h) in M :=
  ⟪∀ j ∈ h, ∀ v A, Cell_d(D,j,v,A) → Includes_d(D,j,A)⟫

theoremₛ Includes_d.change (inc : Includes_d D h A)
    (same : ∀ i, M.mem i h → ∀ v B, Cell_d E i v B ↔ Cell_d D i v B) :
    Includes_d E h A := fun i ih _ _ c => inc i ih _ _ ((same _ ih _ _).mp c)

theoremₛ Includes_d.recode (inc : Includes_d D h A)
    (e : ∀ i, M.mem i h → ∀ f, Rd_entry_d i f B ↔ Rd_entry_d i f A) :
    Includes_d D h B := by
  intro i ih u C c
  obtain ⟨f,m,s⟩ := inc i ih u C c
  exact ⟨f,(e i ih _).mpr m,s⟩

theoremₛ Stage.fixed_map (ctx : Stage Z D h) (inc : Inclusions_d D h)
    (jh : M.mem j h) (ij : M.mem i j) (c : Cell_d D i u B) :
    ∃ f, Map_d D i j f ∧ Fixed_d u f := by
  obtain ⟨_,_,b⟩ := ctx.cell jh
  obtain ⟨f,m,s⟩ := inc j jh _ _ b i ij _ _ c
  exact ⟨f,⟨ij,_,_,b,m⟩,s⟩

theoremₛ Stage.raise_map (ctx : Stage Z D h) (inc : Inclusions_d D h)
    (kh : M.mem k h) (jk : M.mem j k) (m : Map_d D i j f) : Map_d D i k f := by
  have jh := ctx.down kh jk
  obtain ⟨_,_,a⟩ := ctx.cell (ctx.down jh m.1)
  obtain ⟨_,_,b⟩ := ctx.cell jh
  obtain ⟨_,_,c⟩ := ctx.cell kh
  obtain ⟨g,n,s⟩ := ctx.fixed_map inc kh jk b
  obtain ⟨t,l,p⟩ := ctx.compose kh m n
  have eq := graph_eq Z (ctx.arrow jh a b m).fn (ctx.arrow kh a c l).fn
    fun _ _ _ e r => ctx.value kh l (p _ _ _ e (s _ ((ctx.arrow jh a b m).fn.bound_l e).2)) r
  exact eq.symm ▸ l

theoremₛ Splicing.includes (sp : Splicing Z D h k d u w f g)
    (inc : Inclusions_d D h)
    (read : ∀ i t, Rd_entry_d i t A ↔ Splice_d D k w f g i t) : Includes_d D h A := by
  intro i ih v B c
  obtain ⟨_,a⟩ := sp.src
  rcases pred_cases Z sp.succ ih with eq|ik
  · subst i
    obtain ⟨rfl,_⟩ := sp.diag.1.eq sp.kh c a
    exact ⟨f,(read _ _).mpr (.inl ⟨rfl,.inl rfl⟩),sp.split.fixed⟩
  obtain ⟨p,m,s⟩ := sp.fixed_map inc sp.kh ik c
  obtain ⟨t,r,b⟩ := sp.join_end m (.inl rfl)
  refine ⟨t,(read _ _).mpr r,?_⟩
  intro x xv
  have xx := s x xv
  exact b x x x xx (sp.split.fixed _ ((sp.arrow sp.kh c a m).fn.bound_l xx).2)

theoremₛ Arrow_d.enlarge (a : Arrow_d u v f) (sub : M.MemberSubset v w) : Arrow_d u w f := by
  refine ⟨⟨?_,?_,?_⟩,a.2⟩
  · intro t m
    obtain ⟨x,xu,y,yv,k⟩ := a.fn.1 _ m
    exact ⟨x,xu,y,sub _ yv,k⟩
  · intro x xu
    obtain ⟨y,yv,e⟩ := a.fn.2.1 x xu
    exact ⟨y,sub _ yv,e⟩
  exact fun _ _ _ _ _ _ m n => a.eq m n

end InfinitaryCombinatorics.Jensen.Morass
