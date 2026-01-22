{-# OPTIONS --safe #-}
module BTree where

open import Base
open import StructuralLemmas
open import Sum
open import W

private
  variable
    ℓ : Level

treeswᵒ : {A : ltyp ℓ} → (⊤ᵒ ⊕ A) ⇒ finltyp
treeswᵒ .fst (inl _) = Boolᵒ
treeswᵒ .fst (inr a) = ⊥ᵒ
treeswᵒ .snd (inl _) = true ∷ false ∷ []
treeswᵒ .snd (inr a) = []


BTree : (A : ltyp ℓ) → ltyp ℓ
BTree A = Wᵒ (⊤ᵒ ⊕ A) 1 treeswᵒ

leafs : {A : ltyp ℓ} → BTree A ． → ℕ
leafs (sup (inl _) f) = leafs (f true) + leafs (f false)
leafs (sup (inr a) x) = 1



module _
  {A : ltyp ℓ}
  {C : ltyp ℓ}
  {Δ₀ Δ₁ : sply ℓ}
  {c₀ : A ． → C ．}
  {c₁ : C ． → C ． → C ．}
  (δ₀ : {x : A ．} → Δ₁ ⨾ x ∶ A ⊩ c₀ x ∶ C)
  (δ₁ : {p q : C ．} → p ∶ C ⨾ q ∶ C ⊩ c₁ p q ∶ C )
  where

  c : (a : (⊤ᵒ ⊕ A) ．) → (treeswᵒ .fst a ． → C ．) → C ．
  c (inl _) f = c₁ (f true) (f false)
  c (inr x) f = c₀ x

  Δc : (⊤ᵒ ⊕ A) ． → sply ℓ
  Δc (inl _) = ◇
  Δc (inr x) = Δ₁


  δm :  {x : (⊤ᵒ ⊕ A) ．} {g : treeswᵒ .fst x ． → C ．}
    → lin (⊤ᵒ ⊕ A) x ^ 1 ⨾
    Δc x ⨾
    ⨂ (treeswᵒ .fst x) (treeswᵒ .snd x) (λ y → ⟦ C ⟧ .snd (g y))
    ⊩ c x g ∶ C
  δm {x = inl _} {g} = δ₁ {g true} {g false} ∘ (id _ ⨾ᶠ unitr _ ∘ unitl _ ∘ (unitl _ ∘ unitr _) ⨾ᶠ id _ ∘ id _ ⨾ᶠ unitl _)
  δm {x = inr x} {g} = δ₀ ∘ (swap _ _ ∘ unitl _ ⨾ᶠ id _ ∘ unitr _ ⨾ᶠ id _ ∘ id _ ⨾ᶠ unitr _)

  lemma : (a : (⊤ᵒ ⊕ A) ．)
    (f : treeswᵒ .fst a ． → W ((⊤ᵒ ⊕ A) ．) (λ x → treeswᵒ .fst x ．)) →
    ((b : treeswᵒ .fst a ．) →
    Δ₁ ^ leafs (f b) ⊩
    recW (λ a₁ Δ' → Δc a₁ ⨾ ⨂ (treeswᵒ .fst a₁) (treeswᵒ .snd a₁) Δ')
    (f b)) →
    Δ₁ ^ leafs (sup a f) ⊩
    recW (λ a₁ Δ' → Δc a₁ ⨾ ⨂ (treeswᵒ .fst a₁) (treeswᵒ .snd a₁) Δ')
    (sup a f)
  lemma (inl _) f g  = unitl' _ ∘ (id _ ⨾ᶠ unitr' _ ∘ ( g true ⨾ᶠ g false ∘ splyadd))
  lemma (inr x) f g = id _

  recBTreeᵒ : {t : BTree A ．} →
    (Δ₀ ⊩ t ∶ BTree A)
    → Δ₀ ⨾ Δ₁ ^ leafs t ⊩ recW c t ∶ C
  recBTreeᵒ {w} δ = recWᵒ {A = ⊤ᵒ ⊕ A} {1} {treeswᵒ} {C} {c} {p = w} δm δ ∘ id _ ⨾ᶠ elimW lemma w


  -- for type-setting:
  recBTree : (C ． → C ． → C ．) → (A ． → C ．) → BTree A ． → C ．
  recBTree fork leaf = recW c

  recBTreeᵒ' : {t : BTree A ． } →
      (Δ₀ ⊩ t ∶ BTree A)
    → ({x : A ．} → Δ₁ ⨾ x ∶ A ⊩ c₀ x ∶ C)
    → ({y z : C ．} → y ∶ C ⨾ z ∶ C ⊩ c₁ y z ∶ C )
    → Δ₀ ⨾ Δ₁ ^ leafs t ⊩ recBTree c₁ c₀ t ∶ C
  recBTreeᵒ' {t} x x₁ x₂ = recBTreeᵒ {t} x


