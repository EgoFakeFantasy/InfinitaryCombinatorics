import MorassDescend

/-! # Paths through all earlier rows

A path is a graph in the model. Cofinal partial prescriptions will be
extended by taking ancestors, without externally enumerating the rows.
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

set_predicate Path_d / path_m (D h p) in M :=
  ⟪(∃ W, fn0_sat_l(h,W,p)) ∧
    (∀ i x, rd_entry0_sat_l(i,x,p) → Pt_d(D,i,x)) ∧
    ∀ i j x y, i ∈ j → rd_entry0_sat_l(i,x,p) → rd_entry0_sat_l(j,y,p) → Edge_d(D,i,x,j,y)⟫

theoremₛ Path_d.get (p₀ : Path_d D h p) (ih : M.mem i h) : ∃ x, Rd_entry_d i x p := by
  obtain ⟨_,a⟩ := p₀.1
  obtain ⟨x,_,r⟩ := a.2.1 _ ih
  exact ⟨x,r⟩

theoremₛ Path_d.eq (p₀ : Path_d D h p) (a : Rd_entry_d i x p)
    (b : Rd_entry_d i y p) : x = y := by
  obtain ⟨_,r⟩ := p₀.1
  exact Transitions.value_unique r a b

theoremₛ Path_d.idx (p₀ : Path_d D h p) (a : Rd_entry_d i x p) : M.mem i h := by
  obtain ⟨_,r⟩ := p₀.1
  exact (r.bound_l a).1

theoremₛ Path_d.point (p₀ : Path_d D h p) (a : Rd_entry_d i x p) : Pt_d D i x :=
  p₀.2.1 _ _ a

theoremₛ Path_d.edge (p₀ : Path_d D h p) (ij : M.mem i j)
    (a : Rd_entry_d i x p) (b : Rd_entry_d j y p) : Edge_d D i x j y := p₀.2.2 _ _ _ _ ij a b

theoremₛ graph_eq (Z : M.Models ZF) (a : Fn0_d h U p) (b : Fn0_d h V q)
    (same : ∀ i x y, Rd_entry_d i x p → Rd_entry_d i y q → x = y) : p = q := by
  apply Z.1.eq_of_same_members
  have fg := relation_subset Z (fn0_function_l (ZF.modelsKP Z) a).1.1
    (B := q) (fun x y m => by
      obtain ⟨z,_,n⟩ := b.2.1 _ (a.bound_l m).1
      exact (same _ _ _ m n).symm ▸ n)
  have gf := relation_subset Z (fn0_function_l (ZF.modelsKP Z) b).1.1
    (B := p) (fun x y m => by
      obtain ⟨z,_,n⟩ := a.2.1 _ (b.bound_l m).1
      exact (same _ _ _ n m) ▸ n)
  exact fun x => ⟨fg x,gf x⟩

theoremₛ Path_d.ext (p₀ : Path_d D h p) (Z : M.Models ZF) (q₀ : Path_d D h q)
    (same : ∀ i x y, Rd_entry_d i x p → Rd_entry_d i y q → x = y) : p = q := by
  obtain ⟨_,a⟩ := p₀.1
  obtain ⟨_,b⟩ := q₀.1
  exact graph_eq Z a b same

theoremₛ path_bound (Z : M.Models ZF) (D : M.Domain) :
    ∃ W, ∀ i x, Pt_d D i x → M.mem x W := by
  obtainₛ A, a := ⟪⋃D⟫
  obtainₛ B, b := ⟪⋃A⟫
  obtainₛ C, c := ⟪⋃B⟫
  obtainₛ E, e := ⟪⋃C⟫
  obtainₛ W, w := ⟪⋃E⟫
  refine ⟨W,?_⟩
  rintro i x ⟨u,F,⟨z,m,r⟩,xu⟩
  obtain ⟨v,vz,uv⟩ := (kpair_union_l M r u).mpr (.inl rfl)
  exact (w x).mpr ⟨u,(e u).mpr ⟨v,(c v).mpr ⟨z,(rd_entry_bound_l a b m).2,vz⟩,uv⟩,xu⟩

theoremₛ path_set (Z : M.Models ZF) (D h : M.Domain) :
    ∃ P, ∀ p, M.mem p P ↔ Path_d D h p := by
  let I := pairs Z
  obtain ⟨W,b⟩ := path_bound Z D
  obtainₛ A, a := ⟪h × W⟫ using I
  obtainₛ B, e := ⟪𝒫(A)⟫
  obtainₛ P, read := ⟪p ∈ B | Path_d(D,h,p)⟫
  refine ⟨P,fun p => (read p).trans ⟨And.right,fun r => ⟨(e p).mpr ?_,r⟩⟩⟩
  intro z m
  obtain ⟨_,f⟩ := r.1
  obtain ⟨i,ih,x,_,k⟩ := f.1 _ m
  exact (a z).mpr ⟨i,ih,x,b i x (r.point (i := i) ⟨z,k,m⟩),k⟩

theoremₛ higher (Z : M.Models ZF) (l : M.IsLimitOrdinal h) (ih : M.mem i h)
    (jh : M.mem j h) : ∃ k, M.mem k h ∧ M.mem i k ∧ M.mem j k := by
  obtain ⟨a,ah,ia,ja⟩ := max_ex Z l.1 ih jh
  obtain ⟨k,kh,ak⟩ := l.2.2 _ ah
  have ko := l.1.mem kh
  exact ⟨k,kh,sub_lt Z (l.1.mem ih) ia ak ko,sub_lt Z (l.1.mem jh) ja ak ko⟩

theoremₛ Path_d.final (p₀ : Path_d D h p) (ctx : Stage Z D h)
    (q₀ : Path_d D h q)
    (cof : ∀ i, M.mem i h → ∃ j, M.mem i j ∧ ∃ x, Rd_entry_d j x p ∧ Rd_entry_d j x q) :
    p = q := by
  apply p₀.ext Z q₀
  intro i x y a b
  obtain ⟨j,ij,z,r,s⟩ := cof _ (p₀.idx a)
  exact ctx.uniq (p₀.idx r) (p₀.edge ij a r) (q₀.edge ij b s)

end InfinitaryCombinatorics.Jensen.Morass
