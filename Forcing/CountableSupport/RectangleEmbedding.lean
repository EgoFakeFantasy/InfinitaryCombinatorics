import RectangleSlot

/-! Regular embeddings for single checked coordinates into arbitrary later columns. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
variable (row : Row_stage_d M i D V b) (ca : Check_d M b P A) (ct : Check_d M b Q T)
    (next : Row_next_d M i D V b A T t C J)
include Z row ca ct next
variable (O : order C J C) (named : Named_d M D V b A T t)
include O named

/-- Inserting a checked condition over the empty prefix is a
regular embedding into the actual successor row. -/
theoremₛ slot_embed :
    ∃ f, (∀ p x, ent p x f ↔ M.mem p P ∧ Slot_d M i b t b p x) ∧
      Reg_embed_d M P Q P C J C f := by
  obtainₛ W,un := ⟪P ∪ C⟫
  obtainₛ f,graph,entry := ⟪p, x ∈ W | p ∈ P ∧ Slot_d(i,b,t,b,p,x)⟫ using pairs
  have law p x : ent p x f ↔ M.mem p P ∧ Slot_d M i b t b p x := by
    refine (entry p x).trans ⟨fun h => h.2.2,fun h => ?_⟩
    exact ⟨(un p).mpr (.inl h.1),(un x).mpr
      (.inr (slot_mem Z row ca next row.base h.1 h.2)),h⟩
  have base := row.base
  have below {r p y q x} (hr : M.mem r D) (hp : M.mem p P) (py : Slot_d M i b t r p y)
      (qx : ent q x f) : ent y x J ↔ ent p q Q := by
    obtain ⟨hq,k⟩ := (law q x).mp qx
    exact (slot_order Z row ca ct next hr base hp hq py k).trans
      ⟨And.right,fun h => ⟨row.top _ hr,h⟩⟩
  have val {q x} (qx : ent q x f) : M.mem x C :=
    slot_mem Z row ca next base ((law q x).mp qx).1 ((law q x).mp qx).2
  refine ⟨f,law,⟨graph.1,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p hp _
    obtain_dep ⟨x,_,s⟩ := slot Z row ca next base hp
    exact ⟨x,(law p x).mpr ⟨hp,s⟩⟩
  · intro p x px
    have hp := ((law p x).mp px).1
    exact ⟨hp,nz Z hp,val px,nz Z (val px)⟩
  · intro p x y px py
    exact slot_unique Z ((law _ _).mp px).2 ((law _ _).mp py).2
  · intro p q x px qx
    exact slot_injective Z (row.rows b base) ((law _ _).mp px).2 ((law _ _).mp qx).2
  · intro p q x y px qy
    exact below base ((law _ _).mp px).1 ((law _ _).mp px).2 qy
  · intro p q x y px qy
    constructor
    · rintro ⟨z,zx,zy⟩
      obtain_dep ⟨r,a,v,hr,ha,hv,put,vz⟩ := slot_dense Z row ca next named zx.1
      exact ⟨a,⟨ha,nz Z ha,(below hr ha put px).mp
        (O.trans _ _ _ hv zx.1 (val px) vz zx.2.2)⟩,
        (below hr ha put qy).mp (O.trans _ _ _ hv zx.1 (val qy) vz zy)⟩
    rintro ⟨a,ap,aq⟩
    obtain_dep ⟨z,hz,az⟩ := slot Z row ca next base ap.1
    exact ⟨z,⟨hz,nz Z hz,(below base ap.1 az px).mpr ap.2.2⟩,(below base ap.1 az qy).mpr aq⟩
  intro x hx _
  obtain_dep ⟨r,p,y,hr,hp,hy,put,yx⟩ := slot_dense Z row ca next named hx
  refine ⟨p,hp,nz Z hp,?_⟩
  intro q a qa qp
  have hq := ((law _ _).mp qa).1
  obtain_dep ⟨v,hv,qv⟩ := slot Z row ca next hr hq
  have vy := (slot_order Z row ca ct next hr hr hq hp qv put).mpr ⟨row.order.refl _ hr,qp⟩
  have qq := (slot_order Z row ca ct next hr hr hq hq qv qv).mp (O.refl _ hv)
  exact ⟨v,⟨hv,nz Z hv,O.trans _ _ _ hv hy hx vy yx⟩,(below hr hq qv qa).mpr qq.2⟩

theoremₛ slot_later (link : Row_link_d pairs j C J C' J') (L' : order C' J' C') :
    ∃ f, (∀ p x, ent p x f ↔ M.mem p P ∧ Slot_d M i b t b p x) ∧
      Reg_embed_d M P Q P C' J' C' f := by
  obtain_dep ⟨f,law,reg⟩ := slot_embed Z row ca ct next O named
  obtain_dep ⟨g,id',lift⟩ := row_link_embed_l zf link
  obtain_dep ⟨h,comp,big⟩ := reg_embed_comp_l zf L' reg lift
  refine ⟨h,fun p y => (comp p y).trans ?_,big⟩
  constructor
  · rintro ⟨x,hx,xy⟩
    obtain ⟨_,rfl⟩ := (id' x y).mp xy
    exact (law _ _).mp hx
  intro py
  have key := (law p y).mpr py
  exact ⟨y,key,(id' y y).mpr ⟨(reg.domain p y key).2.2.1,rfl⟩⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
