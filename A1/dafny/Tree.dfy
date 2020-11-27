/**
 * Types & type members starting with lowercase letter are considered private.
 */

method Main() {
  var tree := Node( 
    Node(
      Null,
      1,
      Node(
        Null,
        2,
        Null
      )
    ),
    // Null,
    0, 
    Node(
      // Node(
      //   Null,
      //   2,
      //   Null
      // ),
      Null,
      1, 
      Node(
        Null,
        2,
        Node(
          Null,
          3,
          Null
        )
      )
    ) 
  );
  print "Size: ", Size(tree), "; MinDepth: ", MinDepth(tree), "; MaxDepth: ", MaxDepth(tree), "; SumMaxDepth: ", SumMaxDepth(tree);
  assert MinDepth(tree) <= MaxDepth(tree);
}

function method MinDepth(tree: Tree): nat
  ensures MinDepth(tree) <= MaxDepth(tree)
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MinDepth(tree.left);
      var rightDepth := MinDepth(tree.right);
      (if (leftDepth != 0 && leftDepth <= rightDepth) then leftDepth else rightDepth) + 1
}

function method SumMaxDepth(tree: Tree): int
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MaxDepth(tree.left);
      var rightDepth := MaxDepth(tree.right);
      (if (leftDepth != 0 && leftDepth >= rightDepth) then SumMaxDepth(tree.left) else SumMaxDepth(tree.right)) + tree.data
      
}

function method MaxDepth(tree: Tree): nat
  ensures MaxDepth(tree) <= Size(tree)
  decreases tree
{
  if tree == Null
    then 0
    else
      var leftDepth := MaxDepth(tree.left);
      var rightDepth := MaxDepth(tree.right);
      (if (leftDepth != 0 && leftDepth >= rightDepth) then leftDepth else rightDepth) + 1
}

function method Size(tree: Tree): nat 
  decreases tree
  ensures tree == Null ==> Size(tree) == 0
  ensures tree != Null ==> Size(tree) == 1 + Size(tree.left) + Size(tree.right)
{
  if tree == Null
    then 0
  else
    1 + Size(tree.left) + Size(tree.right)
}

datatype Tree = Null | Node(left: Tree, data: int, right: Tree)
