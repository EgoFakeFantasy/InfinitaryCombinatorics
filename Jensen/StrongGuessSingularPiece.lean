import StrongGuessStampGraph

/-! # A stationary piece above each requested length

At cofinality ν strictly above cf κ the sparse marks are bounded.
Hence the first missing marked rank dominates ν. Press down the
stamp itself. This avoids selecting a second stationary set on
which the entire order type of the old row is constant.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


open InfinitaryCombinatorics.Jensen.Morass (Few_d)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Serves_d / servesGuess_m (κ θ G L j δ) in M using I :=
  ⟪∀ E, Oc_club_d(θ,E) → ∃ z C A, rd_entry0_sat_l(z,j,L) ∧
    rd_entry0_sat_l(z,C,G) ∧ Few_d(κ,C) ∧ (∀ x, x ∈ A ↔ x ∈ C ∧ x ∈ E) ∧
    Oc_acc_d(A,z) ∧ Rich_d(κ,δ,z,A)⟫

theoremₛ singular_piece (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (p : Sparse Z κ μ P f) (mk : M.mem μ κ)
    (m : RankMarks Z S F P H) (cut : TrimGraph S F H G) (r : Rows Z κ θ S G)
    (st : Stamps Z ω κ S F P H G L) (dk : M.mem δ κ) :
    ∃ j, M.mem j κ ∧ M.mem δ j ∧ Serves_d (pairs Z) κ θ G L j δ := by
  let I := pairs Z
  obtain ⟨ν,vk,reg,wv,mv,dv⟩ := p.above ctx mk dk
  obtainₛ R, _rel, read := ⟪j, z ∈ θ | j ∈ κ ∧
    Formula.satisfies_isCofinality_iff(ν,z) ∧ rd_entry0_sat_l(z,j,L)⟫ using I
  have step (D) (d : Oc_club_d θ D) : ∃ z, M.mem z D ∧ ∃ j, M.mem j κ ∧
      M.IsCofinality I ν z ∧ Rd_entry_d z j L := by
    obtain ⟨z,n,cf⟩ := oc_club_cf_member_l I ctx.choice ctx.top.reg reg
      (ctx.ht.1.transitive _ ctx.kt _ vk) d
    have zt := d.1.1 _ n
    obtain ⟨j,b⟩ := st.get z ((rows.limits z).mpr
      ((limit_iff rows.height zt).mpr (cf_lim (Z := Z) cf)))
    exact ⟨z,n,j,st.bound b,cf,b⟩
  obtain ⟨j,jk,s⟩ := ctx.press_small read step
  obtain ⟨z,_,cf,b⟩ := s θ (oc_self_club_l ctx.top.lim)
  obtain ⟨D,d⟩ := r.get z (st.key b)
  have dj := (st.high rows p m cut cf mv d b).2 _ dv
  refine ⟨j,jk,dj,?_⟩
  intro E e
  obtain ⟨V,v,u⟩ := ctx.acc_club e
  obtain ⟨y,l,c,h⟩ := s V v
  obtain ⟨C,g⟩ := r.get y (st.key h)
  have small := (st.high rows p m cut c mv g h).1
  obtainₛ A, a := ⟪x ∈ C | x ∈ E⟫
  have co := high_inter ctx.hw wv c ctx.ht.1 (r.bound g) (r.club g) e (u y l) a
  exact ⟨y,C,A,h,g,small,a,co,small.sub (fun _ t => ((a _).mp t).1),
    .inr ⟨μ,ν,p.cf,c,mv,dv⟩⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PickPiece_d / pickPieceGuess_m (κ θ G L f i j) in M using I :=
  ⟪∃ δ, rd_entry0_sat_l(i,δ,f) ∧ δ ∈ j ∧ Serves_d(κ,θ,G,L,j,δ)⟫

theoremₛ choose_pieces (ctx : Context Z ω κ θ) (p : Sparse Z κ μ P f)
    (all : ∀ δ, M.mem δ κ →
      ∃ j, M.mem j κ ∧ M.mem δ j ∧ Serves_d (pairs Z) κ θ G L j δ) :
    ∃ g, M.IsSetFunctionFromTo (pairs Z) g μ κ ∧
      ∀ i δ j, Rd_entry_d i δ f → Rd_entry_d i j g →
        M.mem δ j ∧ Serves_d (pairs Z) κ θ G L j δ := by
  let I := pairs Z
  let φ : BinarySchema 5 := {code := closedₛ pickPieceGuess_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 5 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push θ |>.push G |>.push L |>.push f
  have read i j : φ.denote ρ i j ↔ PickPiece_d I κ θ G L f i j := readₛ pickPieceGuess_sat_l I Z.1 ..
  have total (i) (k : M.mem i μ) : ∃ j, M.mem j κ ∧ φ.denote ρ i j := by
    obtain ⟨δ,l,e⟩ := p.fn.2.2 i k
    obtain ⟨j,b,v⟩ := all _ l
    exact ⟨j,b,(read i j).mpr ⟨δ,e,v⟩⟩
  obtain ⟨g,h,u⟩ := ZFC.uniformize_formula_l I ctx.choice φ ρ total
  refine ⟨g,h,?_⟩
  intro i δ j e d
  obtain ⟨_,b,v⟩ := (read i j).mp (u i j d)
  obtain rfl := p.fn.1.2 _ _ _ e b
  exact v

end InfinitaryCombinatorics.Jensen.StrongGuessing
